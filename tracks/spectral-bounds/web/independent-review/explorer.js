(() => {
  const $ = id => document.getElementById(id);
  const profiles = globalThis.HOGGAR_DATA;
  const layouts = globalThis.SANIGA_LAYOUTS;
  const THEOREM_BASE = 'https://github.com/0thernes/pauli-contextuality-lab/blob/main/lean/HoggarBound/';
  const THEOREM_SOURCES = {
    three_qubit_contexts: 'Corollaries.lean#L92',
    four_qubit_hyperbolic_contexts: 'Quadric.lean#L207',
    octad_troilies_bounds_303_308: 'OctadOvoidQuadrics.lean#L664',
    nine_ovoid_quadrics_bounds_1123_1358: 'OctadOvoidQuadrics.lean#L3349',
    four_qubit_contexts: 'Counting.lean#L237',
    five_qubit_hyperbolic_contexts: 'Quadric.lean#L239',
    five_qubit_contexts: 'Corollaries.lean#L118'
  };
  const THEOREM_PREFIX = {
    octad_troilies_bounds_303_308: 'HoggarBound.OctadOvoidQuadrics.',
    nine_ovoid_quadrics_bounds_1123_1358: 'HoggarBound.OctadOvoidQuadrics.'
  };

  let model, layoutState = null, positions = [], selected = null, hovered = null, running = false;
  let layoutMode = 'saniga';
  let overlayMode = 'all';
  let showGuides = true;

  profiles.forEach(p => {
    const o = document.createElement('option');
    o.value = p.id;
    o.textContent = p.name;
    $('profile').append(o);
  });
  const fmt = n => n.toLocaleString('en-US');

  function activeOverlay() {
    if (!layouts || !model) return null;
    const pid = model.profile.id;
    if (pid === '4h' || pid === '4oct') return layouts.getOctadOverlaySet(model.profile, overlayMode);
    if (pid === '4q9') return layouts.getQ9OverlaySet(model.profile, overlayMode);
    return null;
  }

  function buildOverlayBar() {
    const bar = $('overlay-bar'), pills = $('overlay-pills'), title = $('overlay-title');
    if (!bar || !pills || !layouts) return;
    const pid = model.profile.id;
    pills.replaceChildren();

    const addPill = (id, text, swatchColor = null) => {
      const b = document.createElement('button');
      b.type = 'button';
      b.className = 'pill' + (overlayMode === id ? ' active' : '');
      b.dataset.mode = id;
      if (swatchColor) {
        const s = document.createElement('span');
        s.className = 'swatch';
        s.style.background = swatchColor;
        b.append(s);
      }
      b.append(document.createTextNode(text));
      b.addEventListener('click', () => {
        overlayMode = id;
        buildOverlayBar();
        update();
      });
      pills.append(b);
    };

    const addGuideToggle = (label) => {
      const b = document.createElement('button');
      b.type = 'button';
      b.className = 'pill toggle' + (showGuides ? ' on' : '');
      b.textContent = (showGuides ? '● ' : '○ ') + label;
      b.addEventListener('click', () => {
        showGuides = !showGuides;
        buildOverlayBar();
        draw();
      });
      pills.append(b);
    };

    if (pid === '3f' && layoutMode === 'saniga') {
      bar.hidden = false;
      title.textContent = 'CONWELL HEPTAD ORBITS (M. SANIGA)';
      for (const orb of layouts.HEPTAD_ORBITS) {
        const s = document.createElement('span');
        s.className = 'pill';
        s.style.cursor = 'default';
        const sw = document.createElement('span');
        sw.className = 'swatch';
        sw.style.background = orb.color;
        s.append(sw, document.createTextNode(orb.name));
        pills.append(s);
      }
      addGuideToggle('Heptad spokes');
      return;
    }

    if (pid === '4h' || pid === '4oct') {
      bar.hidden = false;
      title.textContent = 'OCTAD OF 8 QUADRATIC W(5,2) TROILIES (M. SANIGA)';
      addPill('all', pid === '4h' ? 'All Q⁺(7,2) (135)' : 'All Octad Union (134)');
      if (pid === '4h') addPill('octad', 'Octad Union (134)');
      for (const pole of layouts.OCTAD_POLES) addPill(pole.label, `${pole.label}⊥ (63)`);
      if (pid === '4h') addPill('center', 'Center YZYZ (35 lines)');
      if (layoutMode === 'saniga') addGuideToggle('PPIG chords');
      return;
    }

    if (pid === '4q9') {
      bar.hidden = false;
      title.textContent = '9 OVOID-INDEXED Q⁺(7,2)s & BIPARTITE DECOMPOSITION (M. SANIGA)';
      addPill('all', 'All 9Q Union (4,725)');
      addPill('L30', 'Core L₃,₀ (3,150)', '#34d399');
      addPill('L21', 'Bridge L₂,₁ (1,575)', '#c084fc');
      addPill('Q0', '10th Quadric Q₀⁺ (1,575)', '#38bdf8');
      for (const lbl of layouts.OVOID_4Q_LABELS) addPill(lbl, `Q⁺_${lbl}`, '#fbbf24');
      return;
    }

    bar.hidden = true;
  }

  function syncLayoutControl() {
    const sel = $('layout-mode');
    if (!sel || !layouts) return;
    const supported = layouts.supportsSanigaLayout(model.profile.id);
    sel.disabled = !supported;
    if (!supported) {
      layoutMode = 'circular';
      sel.value = 'circular';
    } else {
      sel.value = layoutMode;
    }
    if ($('layout-label')) $('layout-label').style.opacity = supported ? '1' : '0.45';
  }

  function choose() {
    running = false;
    model = new ContextModel(profiles.find(p => p.id === $('profile').value));
    selected = null;
    hovered = null;
    overlayMode = 'all';
    layoutMode = layouts && layouts.supportsSanigaLayout(model.profile.id) ? 'saniga' : 'circular';
    syncLayoutControl();
    buildOverlayBar();
    makeButtons();
    update();
  }

  function makeButtons() {
    $('point-buttons').replaceChildren();
    for (const p of model.profile.points) {
      const b = document.createElement('button');
      b.id = 'point-' + p;
      b.addEventListener('click', () => {
        model.flip(p);
        selected = p;
        update();
        announce(`Flipped ${model.profile.labels[p]}.`);
      });
      $('point-buttons').append(b);
    }
  }

  function update() {
    const p = model.profile, L = p.lines.length, d = model.violations;
    const ov = activeOverlay();
    $('violations').textContent = fmt(d);
    $('context-count').textContent = `of ${fmt(L)} contexts`;
    $('floor').textContent = fmt(p.lowerBound);
    $('witness').textContent = fmt(p.witnessViolations);
    $('success').textContent = (100 * (1 - d / L)).toFixed(1) + '%';
    $('gap').textContent = p.exact ? 'meets the bound exactly' : `${fmt(p.witnessViolations - p.lowerBound)} above our proven floor`;
    $('theorem').textContent = (THEOREM_PREFIX[p.theorem] || 'HoggarBound.') + p.theorem + ' ↗';
    if ($('theorem-link')) $('theorem-link').href = THEOREM_BASE + (THEOREM_SOURCES[p.theorem] || '');
    $('point-count').textContent = `(${p.points.length})`;
    $('result-title').textContent = d === p.lowerBound ? 'The bound is saturated.' : d < p.lowerBound ? 'Candidate counterexample.' : 'The obstruction persists.';
    $('result-copy').textContent = d === p.lowerBound
      ? `This assignment violates exactly ${fmt(d)} contexts. The universal lower bound proves that no assignment can do better.`
      : d < p.lowerBound
        ? 'Export this assignment and check it with the independent verifier. An implementation error must be ruled out before challenging the formal theorem.'
        : `Your assignment violates ${fmt(d)} contexts. Lean proves every assignment must violate at least ${fmt(p.lowerBound)}. ` +
          (p.exact ? 'The stored witness attains that minimum.' : `The stored witness gives an upper bound of ${fmt(p.witnessViolations)}; a gap remains in this lab’s bound.`);

    if ($('formula-box') && $('formula-copy')) {
      if (p.id === '4q9') {
        $('formula-box').innerHTML = 'tr(A<sub>U</sub>³ + 3 A<sub>U</sub>² A<sub>D</sub>) = 96 · (4,725 − 2d)<br>‖A<sub>D</sub>‖<sub>op</sub> ≤ 3 + 12 = 15 (Cl<sub>9</sub>)';
        $('formula-copy').textContent = 'Because 630 lines are removed without deleting points, Lean partitions W(7,2) = U(210) ⊔ D(45), bounds ‖A_D‖_op ≤ 15 via Cl₉ Clifford algebra, and certifies d ≥ 1,123 universally over all ovoids.';
      } else if (p.id === '4oct') {
        $('formula-box').innerHTML = '⋃<sub>i=1..8</sub> W<sub>i</sub>(5,2) = Q⁺(7,2) \\ {YZYZ}<br>tr(A³) = 96 · (1,540 − 2d)';
        $('formula-copy').textContent = 'Every octad of 8 off-quadric poles omits exactly one center point and its 35 lines. Lean proves d ≥ 303 for all 135 single-point deletions simultaneously, with attaining witness 308.';
      } else {
        $('formula-box').innerHTML = 'A = Σ f(v) P<sub>v</sub><br>tr(A³) = 6D · (L − 2d)';
        $('formula-copy').textContent = 'One spectrum encodes the aggregate score of every context. A classical cubic-moment inequality limits that score.';
      }
    }

    if ($('overlay-stats')) {
      if (ov) {
        let ovTot = 0, ovBad = 0;
        p.lines.forEach((line, i) => {
          if (ov.lineFilter(line)) {
            ovTot++;
            if (model.bad[i]) ovBad++;
          }
        });
        $('overlay-stats').textContent = `${ov.label}: ${fmt(ovBad)} / ${fmt(ovTot)} violated (${ovTot ? (100 * ovBad / ovTot).toFixed(1) : '0.0'}%)`;
      } else if (p.id === '3f') {
        $('overlay-stats').textContent = '7 heptad generators · 21 outer pairs · 35 triples (5 rings of 7)';
      } else if (p.id === '4h' || p.id === '4oct') {
        $('overlay-stats').textContent = 'Multiplicity across 8 troilies: 840 (×1) · 420 (×2) · 280 (×3)';
      } else if (p.id === '4q9') {
        $('overlay-stats').textContent = '45 line-free D pts · 210 core U pts · automatic 10th quadric Q₀⁺(7,2)';
      } else {
        $('overlay-stats').textContent = '';
      }
    }

    p.points.forEach(v => {
      const b = $('point-' + v), s = model.signs[v];
      b.className = s < 0 ? 'neg' : 'pos';
      b.textContent = p.labels[v] + (s < 0 ? ' −' : ' +');
      b.setAttribute('aria-label', `Flip ${p.labels[v]}, currently ${s}`);
    });

    $('context-rows').replaceChildren();
    p.lines
      .filter((line, i) => model.bad[i] && (!ov || ov.lineFilter(line)))
      .slice(0, 12)
      .forEach(([u, v, w, s]) => {
        const tr = document.createElement('tr');
        [`${p.labels[u]} · ${p.labels[v]} · ${p.labels[w]}`, s > 0 ? '+1' : '−1', s > 0 ? '−1' : '+1'].forEach(t => {
          const td = document.createElement('td');
          td.textContent = t;
          tr.append(td);
        });
        $('context-rows').append(tr);
      });
    draw();
  }

  function announce(text) { $('action-status').textContent = text; }

  function draw() {
    const c = $('graph'), rect = c.getBoundingClientRect(), dpr = window.devicePixelRatio || 1, w = rect.width, h = rect.height;
    c.width = Math.round(w * dpr);
    c.height = Math.round(h * dpr);
    const ctx = c.getContext('2d');
    ctx.scale(dpr, dpr);
    ctx.clearRect(0, 0, w, h);

    const p = model.profile;
    layoutState = layouts ? layouts.computeLayout(p, layoutMode, w, h) : null;
    positions = layoutState ? layoutState.positions : [];
    const map = layoutState ? layoutState.byCode : new Map();
    const ov = activeOverlay();
    const focusCode = hovered !== null ? hovered : selected;

    if ($('layout-credit') && layoutState) {
      $('layout-credit').textContent = `Layout: ${layoutState.title} — ${layoutState.credit}`;
    }

    // 1. Background geometric structure guides (Saniga Conwell heptad / PPIG / Bipartite rings)
    if (layoutState && layoutState.kind === 'saniga-heptad' && showGuides) {
      ctx.save();
      ctx.strokeStyle = 'rgba(167,243,204,0.12)';
      ctx.lineWidth = 1;
      ctx.beginPath();
      layoutState.heptVerts.forEach((hv, i) => i === 0 ? ctx.moveTo(hv.x, hv.y) : ctx.lineTo(hv.x, hv.y));
      ctx.closePath();
      ctx.stroke();
      ctx.strokeStyle = 'rgba(148,163,184,0.22)';
      for (const sp of layoutState.spokes) {
        ctx.beginPath();
        ctx.moveTo(sp.x1, sp.y1);
        ctx.lineTo(sp.x2, sp.y2);
        ctx.stroke();
      }
      ctx.restore();
    } else if (layoutState && layoutState.kind === 'saniga-ppig' && showGuides) {
      ctx.save();
      ctx.strokeStyle = 'rgba(148,163,184,0.065)';
      ctx.lineWidth = 0.7;
      for (const ch of layoutState.chords) {
        ctx.beginPath();
        ctx.moveTo(ch.x1, ch.y1);
        ctx.lineTo(ch.x2, ch.y2);
        ctx.stroke();
      }
      ctx.restore();
    } else if (layoutState && layoutState.kind === 'saniga-bipartite') {
      ctx.save();
      const cx = w / 2, cy = h / 2, R = Math.min(w, h) * 0.45;
      const ringSpecs = [
        [0.24, 'rgba(251,191,36,0.20)'],
        [0.45, 'rgba(192,132,252,0.18)'],
        [0.71, 'rgba(56,189,248,0.14)'],
        [0.94, 'rgba(52,211,153,0.14)']
      ];
      ctx.lineWidth = 0.8;
      for (const [rr, col] of ringSpecs) {
        ctx.strokeStyle = col;
        ctx.beginPath();
        ctx.arc(cx, cy, R * rr, 0, Math.PI * 2);
        ctx.stroke();
      }
      ctx.restore();
    }

    // 2. Violated commuting contexts (filtered by active overlay and/or selected observable)
    let indices = model.bad.map((b, i) => b ? i : -1).filter(i => i >= 0);
    if (ov) indices = indices.filter(i => ov.lineFilter(p.lines[i]));
    if (selected !== null) indices = indices.filter(i => p.lines[i].slice(0, 3).includes(selected));
    const count = indices.length;
    const drawLimit = ov ? 450 : 350;
    indices = indices.slice(0, drawLimit);

    ctx.lineWidth = selected === null ? (ov ? 0.75 : 0.55) : 1.35;
    ctx.strokeStyle = selected === null ? (ov ? 'rgba(255,141,120,.28)' : 'rgba(255,141,120,.19)') : 'rgba(255,141,120,.72)';
    for (const i of indices) {
      const pts = p.lines[i].slice(0, 3).map(v => map.get(v));
      if (!pts[0] || !pts[1] || !pts[2]) continue;
      ctx.beginPath();
      ctx.moveTo(pts[0].x, pts[0].y);
      ctx.lineTo(pts[1].x, pts[1].y);
      ctx.lineTo(pts[2].x, pts[2].y);
      ctx.closePath();
      ctx.stroke();
    }

    // 3. Geometric parent highlight for hovered/selected node (heptad parent triangle or PPIG Z-X chord)
    if (focusCode !== null && map.has(focusCode) && layoutState) {
      const q = map.get(focusCode);
      if (layoutState.kind === 'saniga-heptad' && q.parents && q.parents.length >= 2) {
        ctx.save();
        ctx.strokeStyle = q.ringColor || '#a7f3cc';
        ctx.lineWidth = 1.6;
        ctx.setLineDash([4, 3]);
        ctx.beginPath();
        q.parents.forEach((k, idx) => {
          const hv = layoutState.heptVerts[k];
          if (idx === 0) ctx.moveTo(hv.x, hv.y);
          else ctx.lineTo(hv.x, hv.y);
        });
        if (q.parents.length === 3) ctx.closePath();
        ctx.stroke();
        ctx.restore();
      } else if (layoutState.kind === 'saniga-ppig' && q.role === 'chord') {
        const zp = map.get(q.z), xp = map.get(q.xEnd);
        if (zp && xp) {
          ctx.save();
          ctx.strokeStyle = '#38bdf8';
          ctx.lineWidth = 1.8;
          ctx.setLineDash([5, 3]);
          ctx.beginPath();
          ctx.moveTo(zp.x, zp.y);
          ctx.lineTo(xp.x, xp.y);
          ctx.stroke();
          ctx.restore();
        }
      }
    }

    // 4. Hollow marker for omitted center pole YZYZ on `4oct`
    if (layoutState && layoutState.kind === 'saniga-ppig' && layoutState.missingCenter) {
      const mc = layoutState.missingCenter;
      ctx.save();
      ctx.strokeStyle = '#fbbf24';
      ctx.lineWidth = 1.6;
      ctx.setLineDash([3, 2]);
      ctx.beginPath();
      ctx.arc(mc.x, mc.y, 7.5, 0, Math.PI * 2);
      ctx.stroke();
      ctx.fillStyle = '#fbbf24';
      ctx.font = '600 9px monospace';
      ctx.textAlign = 'center';
      ctx.fillText('YZYZ (omitted)', mc.x, mc.y - 11);
      ctx.restore();
    }

    // 5. Draw observable nodes
    for (const q of positions) {
      if (!q) continue;
      const inOv = !ov || ov.points.has(q.v);
      const active = q.v === selected || q.v === hovered;
      const rad = active ? Math.max((q.radius || 3.5) + 2.2, 6) : (q.radius || 3);
      ctx.save();
      ctx.globalAlpha = inOv ? 1.0 : 0.16;
      ctx.fillStyle = model.signs[q.v] < 0 ? '#ff8d78' : '#a7f3cc';
      ctx.beginPath();
      ctx.arc(q.x, q.y, rad, 0, Math.PI * 2);
      ctx.fill();
      if (q.ringColor && layoutState.kind !== 'circular') {
        ctx.strokeStyle = active ? '#eef4ed' : q.ringColor;
        ctx.lineWidth = active ? 2 : (q.role === 'heptad' || q.role === 'ovoid' ? 1.7 : 1.15);
        ctx.stroke();
      } else if (active) {
        ctx.strokeStyle = '#eef4ed';
        ctx.lineWidth = 1.6;
        ctx.stroke();
      }
      ctx.restore();
    }

    // 6. Center readout / hovered geometric badge
    const badgeCode = hovered !== null ? hovered : selected;
    const isSparseCenter = !layoutState || layoutState.kind === 'circular' || layoutState.kind === 'saniga-ppig';
    if (badgeCode !== null && map.has(badgeCode)) {
      const q = map.get(badgeCode);
      const sgn = model.signs[badgeCode] < 0 ? '−1' : '+1';
      ctx.save();
      ctx.fillStyle = 'rgba(11,17,20,0.86)';
      const boxW = Math.min(w - 24, 340), boxH = 44, bx = (w - boxW) / 2, by = 10;
      ctx.fillRect(bx, by, boxW, boxH);
      ctx.strokeStyle = '#2a3b40';
      ctx.lineWidth = 1;
      ctx.strokeRect(bx, by, boxW, boxH);
      ctx.fillStyle = '#eef4ed';
      ctx.textAlign = 'center';
      ctx.font = '600 13px "Space Grotesk",monospace';
      ctx.fillText(`${p.labels[badgeCode]}  (${sgn})`, w / 2, by + 18);
      ctx.fillStyle = '#a2b4b8';
      ctx.font = '11px "DM Sans",system-ui';
      ctx.fillText(q.note || `Observable code ${badgeCode}`, w / 2, by + 35);
      ctx.restore();
    } else if (isSparseCenter) {
      ctx.fillStyle = '#eef4ed';
      ctx.textAlign = 'center';
      ctx.font = '500 24px "Space Grotesk",system-ui';
      ctx.fillText(fmt(ov ? count : model.violations), w / 2, h / 2 - 4);
      ctx.fillStyle = '#a2b4b8';
      ctx.font = '10px "Space Grotesk",system-ui';
      ctx.fillText(ov ? 'OVERLAY VIOLATIONS' : 'VIOLATED CONTEXTS', w / 2, h / 2 + 16);
    }

    $('draw-count').textContent = selected !== null
      ? `${fmt(count)} violations touch ${p.labels[selected]}`
      : `${fmt(indices.length)} of ${fmt(count)} ${ov ? 'overlay ' : ''}violations drawn`;
  }

  function hitTest(clientX, clientY) {
    const r = $('graph').getBoundingClientRect(), x = clientX - r.left, y = clientY - r.top;
    let nearest = null, dist = 121;
    for (const q of positions) {
      if (!q) continue;
      const dd = (q.x - x) ** 2 + (q.y - y) ** 2;
      if (dd < dist) { dist = dd; nearest = q; }
    }
    return nearest;
  }

  $('graph').addEventListener('mousemove', e => {
    const hit = hitTest(e.clientX, e.clientY);
    const next = hit ? hit.v : null;
    if (next !== hovered) { hovered = next; draw(); }
  });
  $('graph').addEventListener('mouseleave', () => {
    if (hovered !== null) { hovered = null; draw(); }
  });
  $('graph').addEventListener('click', e => {
    const nearest = hitTest(e.clientX, e.clientY);
    if (nearest) {
      selected = nearest.v;
      model.flip(selected);
      announce(`Flipped ${model.profile.labels[selected]}. Click empty space to show all contexts.`);
    } else {
      selected = null;
    }
    update();
  });

  $('profile').addEventListener('change', () => { choose(); announce('Loaded an independently checked witness.'); });
  if ($('layout-mode')) {
    $('layout-mode').addEventListener('change', () => {
      layoutMode = $('layout-mode').value;
      buildOverlayBar();
      draw();
      announce(`Switched visualization layout to ${layoutMode === 'saniga' ? 'Saniga Geometry' : 'Circular'}.`);
    });
  }
  $('reset').addEventListener('click', () => { running = false; model.reset(); selected = null; update(); announce('Stored witness restored.'); });
  $('random').addEventListener('click', () => { running = false; model.randomize(); selected = null; update(); announce('Random assignment generated in this browser. This is not a quantum random source.'); });
  $('greedy').addEventListener('click', () => {
    if (running) return;
    running = true;
    selected = null;
    let steps = 0;
    function step() {
      if (!running) return;
      const changed = model.bestFlip();
      steps++;
      update();
      if (changed !== null && steps < 80) requestAnimationFrame(step);
      else {
        running = false;
        announce(changed === null
          ? `Reached a single-flip local minimum after ${steps - 1} improvements. This does not prove global optimality.`
          : 'Stopped after 80 improvements; click Improve signs to continue.');
      }
    }
    requestAnimationFrame(step);
  });
  $('export').addEventListener('click', () => {
    const blob = new Blob([model.serialize()], { type: 'text/plain' }), a = document.createElement('a'), url = URL.createObjectURL(blob);
    a.href = url;
    a.download = `hoggar-${model.profile.id}-${model.violations}.txt`;
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    announce('Exported assignment in the C verifier’s witness format.');
  });
  window.addEventListener('resize', draw);
  choose();
})();
