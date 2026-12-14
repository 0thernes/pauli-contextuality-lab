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
    ovoid_splits_960_classification: 'OvoidSplits960.lean#L786',
    theorem_28_nonad_elliptic_252_bridge: 'NonadElliptic252.lean#L3682',
    four_qubit_contexts: 'Counting.lean#L237',
    five_qubit_hyperbolic_contexts: 'Quadric.lean#L239',
    five_qubit_contexts: 'Corollaries.lean#L118'
  };
  const THEOREM_PREFIX = {
    octad_troilies_bounds_303_308: 'HoggarBound.OctadOvoidQuadrics.',
    nine_ovoid_quadrics_bounds_1123_1358: 'HoggarBound.OctadOvoidQuadrics.',
    ovoid_splits_960_classification: 'HoggarBound.OvoidSplits960.',
    theorem_28_nonad_elliptic_252_bridge: 'HoggarBound.NonadElliptic252.'
  };

  let model, layoutState = null, positions = [], selected = null, hovered = null, hoveredPanel = null, running = false;
  let layoutMode = 'saniga';
  let overlayMode = 'all';
  let showGuides = true;
  let showLabels = true;
  let usePlate2Labels4Q = false;
  let ovoidAg23Idx = 4; // Metod Saniga's Dec 5 PDF ovoid O4
  let ovoidSplitIdx = 0; // 12|34
  let ovoidPencilOn = false;
  let ovoidSpreadOn = true;

  profiles.forEach(p => {
    const o = document.createElement('option');
    o.value = p.id;
    o.textContent = p.name;
    $('profile').append(o);
  });
  const fmt = n => n.toLocaleString('en-US');

  function displayLabel(profile, code) {
    if (profile.id === '3f' && usePlate2Labels4Q && layouts && layouts.ISO_3Q_TO_4Q_LABEL.has(code)) {
      return layouts.ISO_3Q_TO_4Q_LABEL.get(code);
    }
    return profile.labels[code] || (layouts ? layouts.codeToPauli(profile.qubits, code) : String(code));
  }

  function activeOverlay() {
    if (!layouts || !model) return null;
    const pid = model.profile.id;
    if (pid === '3f') return layouts.getHeptadOverlaySet(model.profile, overlayMode);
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

    const addToggle = (state, label, onToggle) => {
      const b = document.createElement('button');
      b.type = 'button';
      b.className = 'pill toggle' + (state ? ' on' : '');
      b.textContent = (state ? '● ' : '○ ') + label;
      b.addEventListener('click', () => {
        onToggle();
        buildOverlayBar();
        update();
      });
      pills.append(b);
    };

    if (pid === '3f' && layoutMode === 'saniga') {
      bar.hidden = false;
      title.textContent = 'CONWELL HEPTAD PLATE 2 (M. SANIGA · 7 + 21 + 35)';
      addPill('all', 'All W(5,2) (315)');
      addPill('klein35', '35 Triples / Q⁺(5,2) (105)');
      addPill('heptad28', '7 Heptad + 21 Pairs');
      for (const orb of layouts.HEPTAD_ORBITS) addPill(orb.id, orb.name, orb.color);
      addToggle(showGuides, '5 Triangles & spokes', () => { showGuides = !showGuides; });
      addToggle(showLabels, 'Labels', () => { showLabels = !showLabels; });
      addToggle(usePlate2Labels4Q, '4Q Plate-2 labels (YZIX…)', () => { usePlate2Labels4Q = !usePlate2Labels4Q; });
      return;
    }

    if (pid === '4h' && layoutMode === 'ovoid-ag23') {
      bar.hidden = false;
      title.textContent = '960-OVOID AG(2,3) SPLITS (4ov-ag23 · M. SANIGA DEC 5, 2026 · SYNCHRONIZED WITH PLATE 1 PPIG)';
      layouts.TRIPLE_GRID_OVOIDS_4Q.forEach((ov, i) => {
        const b = document.createElement('button');
        b.type = 'button';
        b.className = 'pill' + (ovoidAg23Idx === i ? ' active' : '');
        b.textContent = `${ov.id} (Sp ${ov.spread}${ov.metod ? ' ★' : ''})`;
        b.addEventListener('click', () => { ovoidAg23Idx = i; buildOverlayBar(); update(); });
        pills.append(b);
      });
      layouts.OVOID_AG23_SPLITS.forEach((sp, i) => {
        const b = document.createElement('button');
        b.type = 'button';
        b.className = 'pill' + (ovoidSplitIdx === i ? ' active' : '');
        b.textContent = `Split ${sp.id}`;
        b.addEventListener('click', () => { ovoidSplitIdx = i; buildOverlayBar(); update(); });
        pills.append(b);
      });
      addToggle(ovoidPencilOn, '4-Line YYYY-Pencil', () => { ovoidPencilOn = !ovoidPencilOn; });
      addToggle(ovoidSpreadOn, 'Highlight 33-pt Spread on PPIG', () => { ovoidSpreadOn = !ovoidSpreadOn; });
      return;
    }

    if (pid === '4h' || pid === '4oct') {
      bar.hidden = false;
      title.textContent = layoutMode === 'octad-plate'
        ? 'OCTAD OF 8 TROILIES 9-PPIG PLATE 3 (M. SANIGA · CLICK ANY MINI-PPIG TO FOCUS)'
        : 'PPIG PLATE 1 & OCTAD OF 8 QUADRATIC W(5,2) TROILIES (M. SANIGA)';
      addPill('all', pid === '4h' ? 'All Q⁺(7,2) (135)' : 'All Octad Union (134)');
      if (pid === '4h') addPill('octad', 'Octad Union (134)');
      addPill('mult1', 'Mult ×1 (840)');
      addPill('mult2', 'Mult ×2 (420)');
      addPill('mult3', 'Mult ×3 (280)');
      for (const pole of layouts.OCTAD_POLES) addPill(pole.label, `${pole.label}⊥ (63)`);
      if (pid === '4h') addPill('center', 'Center YZYZ (35 lines)');
      if (layoutMode === 'saniga') {
        addToggle(showGuides, 'PPIG chords', () => { showGuides = !showGuides; });
        addToggle(showLabels, '30-gon labels', () => { showLabels = !showLabels; });
      }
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
    const pid = model.profile.id;
    const supported = layouts.supportsSanigaLayout(pid);
    const octOpt = sel.querySelector('option[value="octad-plate"]');
    if (octOpt) octOpt.hidden = !layouts.supportsOctadPlate(pid);
    const agOpt = sel.querySelector('option[value="ovoid-ag23"]');
    if (agOpt) agOpt.hidden = !layouts.supportsOvoidAg23(pid);
    sel.disabled = !supported;
    if (!supported) {
      layoutMode = 'circular';
      sel.value = 'circular';
    } else {
      if (layoutMode === 'octad-plate' && !layouts.supportsOctadPlate(pid)) layoutMode = 'saniga';
      if (layoutMode === 'ovoid-ag23' && !layouts.supportsOvoidAg23(pid)) layoutMode = 'saniga';
      sel.value = layoutMode;
    }
    if ($('layout-label')) $('layout-label').style.opacity = supported ? '1' : '0.45';
  }

  function choose() {
    running = false;
    model = new ContextModel(profiles.find(p => p.id === $('profile').value));
    selected = null;
    hovered = null;
    hoveredPanel = null;
    overlayMode = 'all';
    if (model.profile.id === '4oct') {
      layoutMode = 'octad-plate';
    } else {
      layoutMode = layouts && layouts.supportsSanigaLayout(model.profile.id) ? 'saniga' : 'circular';
    }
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
        announce(`Flipped ${displayLabel(model.profile, p)}.`);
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
        $('formula-box').innerHTML = 'd(E′) = 252 ⇒ 5 × 252 = 1,260 ≤ d(ℒ<sub>9Q</sub>) ≤ 1,358<br>tr(A<sub>U</sub>³ + 3 A<sub>U</sub>² A<sub>D</sub>) = 96·(4,725−2d) · ‖A<sub>D</sub>‖<sub>op</sub> ≤ 15 (Cl<sub>9</sub>)';
        $('formula-copy').textContent = 'Theorem 26 certifies d ≥ 1,123 in pure Lean via Cl₉ (‖A_D‖_op ≤ 15). Theorem 28 lifts this by +137 to 1,260 ≤ d ≤ 1,358 (open gap 98): S₁₀ Decad 24-uniformly covers ℒ₉Q by 120 punctured elliptic quadrics E′ (exact d(E′)=252 via Lean 420-grid/10-section super-pigeonhole n ≤ 89 + zero-float exact-integer SDP on all 18,240 matrices), beating the universal 1,365 CSS barrier by 7.';
      } else if (p.id === '4oct') {
        $('formula-box').innerHTML = '⋃<sub>i=1..8</sub> W<sub>i</sub>(5,2) = Q⁺(7,2) \\ {YZYZ}<br>d = 308 exact (OctadExact308 · 3-stage double counting)';
        $('formula-copy').textContent = 'Every octad of 8 off-quadric poles omits one center point and its 35 lines. Lean proves d ≥ 303 via spectral floor and closes [303, 308] to exact universal d = 308 across all 135 single-point deletions (OctadExact308.lean).';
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
        $('overlay-stats').textContent = usePlate2Labels4Q
          ? 'Exact Sp(6,2) Plate-2 isomorphism: 7 heptad (YZIX…IYXX) · 21 outer pairs · 35 inner triples = Q⁺(5,2)'
          : '7 Conwell heptad vertices · 21 outer pairs · 35 triples (5 dotted colored triangles)';
      } else if (p.id === '4h' && layoutMode === 'ovoid-ag23') {
        const ovObj = layouts.TRIPLE_GRID_OVOIDS_4Q[ovoidAg23Idx];
        const spObj = layouts.OVOID_AG23_SPLITS[ovoidSplitIdx];
        $('overlay-stats').textContent = `Theorem 27 (${ovObj.id}, Split ${spObj.id}): 960 ovoids = 760 (0-grid) + 192 (1-grid) + 0 (2-grid) + 8 (3-grid) · 216/216 AG(2,3) · H_O² = 9I`;
      } else if (p.id === '4h' || p.id === '4oct') {
        $('overlay-stats').textContent = 'Multiplicity across 8 troilies: 840 (×1) · 420 (×2) · 280 (×3) · 35 omitted through YZYZ';
      } else if (p.id === '4q9') {
        $('overlay-stats').textContent = 'Theorem 28: d(E′)=252 ⇒ 1,260 ≤ d ≤ 1,358 (open; beats CSS 1,365 by 7) · 45 D pts · 210 U pts · S₁₀ Decad';
      } else {
        $('overlay-stats').textContent = '';
      }
    }

    p.points.forEach(v => {
      const b = $('point-' + v), s = model.signs[v];
      b.className = s < 0 ? 'neg' : 'pos';
      b.textContent = displayLabel(p, v) + (s < 0 ? ' −' : ' +');
      b.setAttribute('aria-label', `Flip ${displayLabel(p, v)}, currently ${s}`);
    });

    $('context-rows').replaceChildren();
    p.lines
      .filter((line, i) => model.bad[i] && (!ov || ov.lineFilter(line)))
      .slice(0, 12)
      .forEach(([u, v, w, s]) => {
        const tr = document.createElement('tr');
        [`${displayLabel(p, u)} · ${displayLabel(p, v)} · ${displayLabel(p, w)}`, s > 0 ? '+1' : '−1', s > 0 ? '−1' : '+1'].forEach(t => {
          const td = document.createElement('td');
          td.textContent = t;
          tr.append(td);
        });
        $('context-rows').append(tr);
      });
    draw();
  }

  function announce(text) { $('action-status').textContent = text; }

  function drawOctadPlate(ctx, w, h, p, ov) {
    const ls = layoutState;
    const focusCode = hovered !== null ? hovered : selected;

    // 1. Bold central octagon framing the central YZYZ PPIG (matching Plate 3)
    ctx.save();
    ctx.strokeStyle = 'rgba(238,244,237,0.85)';
    ctx.lineWidth = 2.4;
    ctx.beginPath();
    ls.octagonVerts.forEach((pt, idx) => idx === 0 ? ctx.moveTo(pt.x, pt.y) : ctx.lineTo(pt.x, pt.y));
    ctx.closePath();
    ctx.stroke();
    ctx.restore();

    // 2. Render all 9 synchronized miniature PPIG diagrams
    for (const panel of ls.panels) {
      const pl = panel.layout;
      const isFocusedPanel = hoveredPanel === panel.id || overlayMode === panel.id;

      ctx.save();
      if (isFocusedPanel) {
        ctx.strokeStyle = 'rgba(167,243,204,0.55)';
        ctx.lineWidth = 1.4;
        ctx.beginPath();
        ctx.arc(panel.cx, panel.cy, panel.R * 1.04, 0, Math.PI * 2);
        ctx.stroke();
      }

      // Faint interior chords framing each mini-PPIG's central circular hole
      ctx.strokeStyle = 'rgba(148,163,184,0.16)';
      ctx.lineWidth = 0.45;
      for (const ch of pl.interiorChords) {
        ctx.beginPath();
        ctx.moveTo(ch.x1, ch.y1);
        ctx.lineTo(ch.x2, ch.y2);
        ctx.stroke();
      }

      // 135 observables: solid filled = inside pole⊥ cap Q+(7,2); hollow ring = outside
      for (const q of pl.positions) {
        if (!q) continue;
        const inTroily = panel.blackSet.has(q.v);
        const isHit = focusCode !== null && q.v === focusCode;
        const r = isHit ? Math.max(q.radius * 2.0, 3.6) : Math.max(q.radius * 0.92, 1.35);
        ctx.beginPath();
        ctx.arc(q.x, q.y, r, 0, Math.PI * 2);
        if (isHit) {
          ctx.fillStyle = inTroily ? '#fbbf24' : '#38bdf8';
          ctx.fill();
          ctx.strokeStyle = '#ffffff';
          ctx.lineWidth = 1.1;
          ctx.stroke();
        } else if (inTroily) {
          ctx.fillStyle = model.signs[q.v] < 0 ? '#ff8d78' : '#eef4ed';
          ctx.fill();
        } else {
          ctx.fillStyle = '#0b1114';
          ctx.fill();
          ctx.strokeStyle = 'rgba(148,163,184,0.45)';
          ctx.lineWidth = 0.55;
          ctx.stroke();
        }
      }

      // Pole label centered inside each mini-PPIG circular void (matching Plate 3)
      ctx.fillStyle = panel.isCenter ? '#fbbf24' : (isFocusedPanel ? '#a7f3cc' : '#eef4ed');
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.font = `700 ${panel.isCenter ? 12 : 10}px "Space Grotesk",monospace`;
      ctx.fillText(panel.label, panel.cx, panel.cy);
      ctx.font = '500 8px "DM Sans",system-ui';
      ctx.fillStyle = '#a2b4b8';
      ctx.fillText(panel.isCenter ? '71 pts' : '63 pts', panel.cx, panel.cy + (panel.isCenter ? 12 : 10));
      ctx.restore();
    }

    // 3. Synchronized hover badge across all 9 PPIGs
    if (focusCode !== null && ls.membership.has(focusCode)) {
      const poles = ls.membership.get(focusCode);
      const lbl = displayLabel(p, focusCode);
      const sgn = p.points.includes(focusCode) ? (model.signs[focusCode] < 0 ? '−1' : '+1') : 'omitted';
      ctx.save();
      ctx.fillStyle = 'rgba(11,17,20,0.90)';
      const boxW = Math.min(w - 20, 420), boxH = 44, bx = (w - boxW) / 2, by = 8;
      ctx.fillRect(bx, by, boxW, boxH);
      ctx.strokeStyle = '#2a3b40';
      ctx.lineWidth = 1;
      ctx.strokeRect(bx, by, boxW, boxH);
      ctx.fillStyle = '#eef4ed';
      ctx.textAlign = 'center';
      ctx.font = '600 12px "Space Grotesk",monospace';
      ctx.fillText(`${lbl} (${sgn}) · inside ${poles.length} of 8 troilies`, w / 2, by + 17);
      ctx.fillStyle = '#a7f3cc';
      ctx.font = '10.5px "Space Grotesk",monospace';
      ctx.fillText(poles.length ? poles.join(' · ') : 'Omitted pole YZYZ (in 0 of 8 troilies)', w / 2, by + 34);
      ctx.restore();
    }

    $('draw-count').textContent = 'Plate 3: 8 quadratic W(5,2) troilies (63 pts each) around central YZYZ (71 pts) · click any PPIG to focus';
  }

  function drawOvoidAg23Plate(ctx, w, h, p) {
    const ls = layoutState;
    const focusCode = hovered !== null ? hovered : selected;
    const { leftW, agNodes, boldLines, thinLines, pencilKeys, ovoidSet, spreadUnionSet, ppigPane, split } = ls;

    ctx.save();
    ctx.strokeStyle = 'rgba(148,163,184,0.22)';
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(leftW, 14);
    ctx.lineTo(leftW, h - 14);
    ctx.stroke();

    ctx.fillStyle = '#eef4ed';
    ctx.font = '700 11px "Space Grotesk",monospace';
    ctx.textAlign = 'center';
    ctx.fillText(`AG(2,3) ${ls.ovoid.id} · Split ${split.id} (6 Bold + 6 Thin)`, leftW / 2, 20);
    ctx.fillText(`Synchronized Plate 1 PPIG · Q⁺(7,2)`, leftW + (w - leftW) / 2, 20);

    const cxAG = agNodes.reduce((s, a) => s + a.x, 0) / 9;
    const cyAG = agNodes.reduce((s, a) => s + a.y, 0) / 9;
    function strokeAgLine(L, isBold) {
      const key = L.codes.slice().sort((a, b) => a - b).join(',');
      const inPencil = ovoidPencilOn && pencilKeys.has(key);
      const pts = L.idx.map((i) => agNodes[i]).sort((a, b) => a.x - b.x || a.y - b.y);
      ctx.save();
      if (inPencil) {
        ctx.strokeStyle = '#fbbf24';
        ctx.lineWidth = isBold ? 4.2 : 2.8;
        ctx.setLineDash(isBold ? [] : [6, 3]);
      } else if (isBold) {
        ctx.strokeStyle = L.sign < 0 ? '#f87171' : '#eef4ed';
        ctx.lineWidth = 3.0;
        ctx.setLineDash([]);
      } else {
        ctx.strokeStyle = L.sign < 0 ? '#f87171' : '#38bdf8';
        ctx.lineWidth = 1.45;
        ctx.setLineDash(L.sign < 0 ? [5, 3] : []);
      }
      const [p0, p1, p2] = pts;
      const area = Math.abs((p1.x - p0.x) * (p2.y - p0.y) - (p2.x - p0.x) * (p1.y - p0.y));
      ctx.beginPath();
      if (area < 1.0) {
        ctx.moveTo(p0.x, p0.y);
        ctx.lineTo(p2.x, p2.y);
      } else {
        const byA = pts.slice().sort((a, b) => Math.atan2(a.y - cyAG, a.x - cxAG) - Math.atan2(b.y - cyAG, b.x - cxAG));
        const d01 = Math.hypot(byA[0].x - byA[1].x, byA[0].y - byA[1].y);
        const d12 = Math.hypot(byA[1].x - byA[2].x, byA[1].y - byA[2].y);
        const d20 = Math.hypot(byA[2].x - byA[0].x, byA[2].y - byA[0].y);
        let a, b, c;
        if (d20 >= d01 && d20 >= d12) { a = byA[0]; b = byA[1]; c = byA[2]; }
        else if (d01 >= d12 && d01 >= d20) { a = byA[1]; b = byA[2]; c = byA[0]; }
        else { a = byA[2]; b = byA[0]; c = byA[1]; }
        const mx = (a.x + c.x) / 2, my = (a.y + c.y) / 2;
        ctx.moveTo(a.x, a.y);
        ctx.quadraticCurveTo(2 * b.x - mx, 2 * b.y - my, c.x, c.y);
      }
      ctx.stroke();
      ctx.restore();
    }
    thinLines.forEach((L) => strokeAgLine(L, false));
    boldLines.forEach((L) => strokeAgLine(L, true));

    const bSlots = split.boldSlots;
    for (const nd of agNodes) {
      const isHit = focusCode === nd.v;
      const rx = 25, ry = 13;
      ctx.save();
      ctx.fillStyle = isHit ? '#fbbf24' : (nd.isYYYY ? '#450a0a' : '#101b20');
      ctx.strokeStyle = isHit ? '#ffffff' : (nd.isYYYY ? '#f87171' : '#94a3b8');
      ctx.lineWidth = isHit ? 2.4 : (nd.isYYYY ? 2.0 : 1.3);
      ctx.beginPath();
      ctx.roundRect(nd.x - rx, nd.y - ry, 2 * rx, 2 * ry, 6);
      ctx.fill();
      ctx.stroke();
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      const step = 10;
      const sx = nd.x - 1.5 * step;
      for (let q = 0; q < 4; q++) {
        const isB = bSlots.includes(q);
        ctx.font = isB ? '800 12px ui-monospace,monospace' : 'italic 500 11.5px ui-monospace,monospace';
        ctx.fillStyle = isHit ? '#0b1114' : (nd.isYYYY ? '#fca5a5' : (isB ? '#eef4ed' : '#7dd3fc'));
        ctx.fillText(nd.label[q], sx + q * step, nd.y + 0.5);
      }
      ctx.restore();
    }

    ctx.strokeStyle = 'rgba(148,163,184,0.14)';
    ctx.lineWidth = 0.55;
    for (const ch of ppigPane.interiorChords) {
      ctx.beginPath(); ctx.moveTo(ch.x1, ch.y1); ctx.lineTo(ch.x2, ch.y2); ctx.stroke();
    }
    for (const q of ppigPane.positions) {
      if (!q) continue;
      const inOv = ovoidSet.has(q.v);
      const inSp = ovoidSpreadOn && spreadUnionSet.has(q.v);
      const isHit = focusCode === q.v;
      const r = isHit ? 6.0 : (inOv ? 4.8 : (inSp ? 3.2 : 1.7));
      ctx.beginPath();
      ctx.arc(q.x, q.y, r, 0, Math.PI * 2);
      if (isHit) {
        ctx.fillStyle = '#fbbf24'; ctx.fill();
        ctx.strokeStyle = '#ffffff'; ctx.lineWidth = 1.4; ctx.stroke();
      } else if (inOv) {
        ctx.fillStyle = q.v === 255 ? '#f87171' : '#34d399'; ctx.fill();
        ctx.strokeStyle = '#ffffff'; ctx.lineWidth = 0.9; ctx.stroke();
      } else if (inSp) {
        ctx.fillStyle = 'rgba(125,211,252,0.75)'; ctx.fill();
      } else {
        ctx.fillStyle = 'rgba(148,163,184,0.32)'; ctx.fill();
      }
    }
    ctx.restore();

    $('draw-count').textContent = `4ov-ag23: ${ls.ovoid.id} (Spread ${ls.ovoid.spread}) on Split ${split.id} · 6 bold + 6 thin = AG(2,3) · hover any node to synchronize with Plate 1 PPIG`;
  }

  function draw() {
    const c = $('graph'), rect = c.getBoundingClientRect(), dpr = window.devicePixelRatio || 1, w = rect.width, h = rect.height;
    c.width = Math.round(w * dpr);
    c.height = Math.round(h * dpr);
    const ctx = c.getContext('2d');
    ctx.scale(dpr, dpr);
    ctx.clearRect(0, 0, w, h);

    const p = model.profile;
    layoutState = layouts ? layouts.computeLayout(p, layoutMode, w, h, { ovoidIdx: ovoidAg23Idx, splitIdx: ovoidSplitIdx }) : null;
    positions = layoutState ? layoutState.positions : [];
    const map = layoutState ? layoutState.byCode : new Map();
    const ov = activeOverlay();
    const focusCode = hovered !== null ? hovered : selected;

    if ($('layout-credit') && layoutState) {
      $('layout-credit').textContent = `Layout: ${layoutState.title} — ${layoutState.credit}`;
    }

    if (layoutState && layoutState.kind === 'saniga-ovoid-ag23') {
      drawOvoidAg23Plate(ctx, w, h, p);
      return;
    }

    if (layoutState && layoutState.kind === 'saniga-octad-plate') {
      drawOctadPlate(ctx, w, h, p, ov);
      return;
    }

    // 1. Background geometric structure guides (Plate 2 Conwell Heptad / Plate 1 PPIG / Bipartite rings)
    if (layoutState && layoutState.kind === 'saniga-heptad') {
      ctx.save();
      if (showGuides) {
        // Outer heptagon perimeter
        ctx.strokeStyle = 'rgba(167,243,204,0.16)';
        ctx.lineWidth = 1;
        ctx.beginPath();
        layoutState.heptVerts.forEach((hv, i) => i === 0 ? ctx.moveTo(hv.x, hv.y) : ctx.lineTo(hv.x, hv.y));
        ctx.closePath();
        ctx.stroke();

        // 21 outer radial pair spokes
        ctx.strokeStyle = 'rgba(148,163,184,0.28)';
        ctx.lineWidth = 0.9;
        for (const sp of layoutState.spokes) {
          ctx.beginPath();
          ctx.moveTo(sp.x1, sp.y1);
          ctx.lineTo(sp.x2, sp.y2);
          ctx.stroke();
        }

        // Exact 5 canonical colored triangles from Plate 2 (linear-troily-heptad.pdf)
        for (const tri of layoutState.canonicalTriangles) {
          ctx.strokeStyle = tri.color;
          ctx.globalAlpha = 0.55;
          ctx.lineWidth = 1.35;
          ctx.beginPath();
          tri.verts.forEach((vk, idx) => {
            const hv = layoutState.heptVerts[vk];
            if (idx === 0) ctx.moveTo(hv.x, hv.y);
            else ctx.lineTo(hv.x, hv.y);
          });
          ctx.closePath();
          ctx.stroke();
        }
        ctx.globalAlpha = 1.0;
      }

      // Central III / IIII hexagon (Plate 2 center anchor)
      const ch = layoutState.centerHex;
      ctx.fillStyle = '#0e171b';
      ctx.strokeStyle = '#94a3b8';
      ctx.lineWidth = 1.2;
      ctx.beginPath();
      for (let k = 0; k < 6; k++) {
        const a = -Math.PI / 2 + (Math.PI * k) / 3;
        const hx = ch.x + ch.r * Math.cos(a);
        const hy = ch.y + ch.r * Math.sin(a);
        if (k === 0) ctx.moveTo(hx, hy);
        else ctx.lineTo(hx, hy);
      }
      ctx.closePath();
      ctx.fill();
      ctx.stroke();
      ctx.fillStyle = '#eef4ed';
      ctx.font = '700 8.5px "Space Grotesk",monospace';
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.fillText(usePlate2Labels4Q ? 'IIII' : ch.label, ch.x, ch.y);
      ctx.restore();
    } else if (layoutState && layoutState.kind === 'saniga-ppig' && showGuides) {
      ctx.save();
      // Subtle 30-gon perimeter + exact 75 interior chords framing the tangent-chord central hole
      ctx.strokeStyle = 'rgba(148,163,184,0.16)';
      ctx.lineWidth = 0.8;
      ctx.beginPath();
      ctx.arc(layoutState.cx, layoutState.cy, layoutState.R30, 0, Math.PI * 2);
      ctx.stroke();

      ctx.strokeStyle = 'rgba(148,163,184,0.13)';
      ctx.lineWidth = 0.7;
      for (const ch of layoutState.interiorChords) {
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
        ctx.lineWidth = 2.0;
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
      } else if (layoutState.kind === 'saniga-ppig' && (q.role === 'chord' || q.role === 'outer-rim')) {
        const zp = map.get(q.z), xp = map.get(q.xEnd);
        if (zp && xp) {
          ctx.save();
          ctx.strokeStyle = '#38bdf8';
          ctx.lineWidth = 2.0;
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
      ctx.lineWidth = 1.7;
      ctx.setLineDash([3, 2]);
      ctx.beginPath();
      ctx.arc(mc.x, mc.y, 7.2, 0, Math.PI * 2);
      ctx.stroke();
      ctx.fillStyle = '#fbbf24';
      ctx.font = '600 9px monospace';
      ctx.textAlign = 'center';
      ctx.fillText('YZYZ (omitted)', mc.x, mc.y - 11);
      ctx.restore();
    }

    // 5. Draw observable nodes + Plate 2 colored dots + optional crisp canvas labels
    for (const q of positions) {
      if (!q) continue;
      const inOv = !ov || ov.points.has(q.v);
      const active = q.v === selected || q.v === hovered;
      const rad = active ? Math.max((q.radius || 3.5) + 2.2, 6.2) : (q.radius || 3);
      ctx.save();
      ctx.globalAlpha = inOv ? 1.0 : 0.16;
      ctx.fillStyle = model.signs[q.v] < 0 ? '#ff8d78' : '#a7f3cc';
      ctx.beginPath();
      ctx.arc(q.x, q.y, rad, 0, Math.PI * 2);
      ctx.fill();
      if (q.ringColor && layoutState.kind !== 'circular') {
        ctx.strokeStyle = active ? '#eef4ed' : q.ringColor;
        ctx.lineWidth = active ? 2.1 : (q.role === 'heptad' || q.role === 'ovoid' ? 1.9 : 1.25);
        ctx.stroke();
      } else if (active) {
        ctx.strokeStyle = '#eef4ed';
        ctx.lineWidth = 1.6;
        ctx.stroke();
      }

      // Plate 2 exact colored indicator dot beside the 5 canonical triangle-product nodes
      if (layoutState && layoutState.kind === 'saniga-heptad' && q.dotted && showGuides) {
        const dx = q.x - w / 2, dy = q.y - h / 2;
        const len = Math.hypot(dx, dy) || 1;
        const dotX = q.x + (dx / len) * (rad + 4.5);
        const dotY = q.y + (dy / len) * (rad + 4.5);
        ctx.fillStyle = q.ringColor;
        ctx.beginPath();
        ctx.arc(dotX, dotY, 2.7, 0, Math.PI * 2);
        ctx.fill();
      }

      // Crisp toggleable labels for Plate 2 (all 7 heptad + 21 outer + 35 inner on large canvas) and Plate 1 (30 big Z/X)
      if (showLabels && inOv && layoutState) {
        if (layoutState.kind === 'saniga-heptad' && (q.role === 'heptad' || w >= 420)) {
          const lbl = displayLabel(p, q.v);
          ctx.fillStyle = q.role === 'heptad' ? '#eef4ed' : 'rgba(238,244,237,0.82)';
          ctx.font = q.role === 'heptad' ? '700 8.5px "Space Grotesk",monospace' : '500 7.2px "Space Grotesk",monospace';
          ctx.textAlign = 'center';
          ctx.textBaseline = 'middle';
          const yOff = q.role === 'heptad' ? -(rad + 6.5) : (rad + 6.5);
          ctx.fillText(lbl, q.x, q.y + yOff);
        } else if (layoutState.kind === 'saniga-ppig' && (q.role === 'Z-solid' || q.role === 'X-solid') && w >= 420) {
          const lbl = displayLabel(p, q.v);
          const lx = layoutState.cx + (layoutState.R_RIM + 17) * Math.cos(q.ang);
          const ly = layoutState.cy + (layoutState.R_RIM + 17) * Math.sin(q.ang);
          ctx.fillStyle = q.role === 'Z-solid' ? '#7dd3fc' : '#fde68a';
          ctx.font = '600 7.2px "Space Grotesk",monospace';
          ctx.textAlign = 'center';
          ctx.textBaseline = 'middle';
          ctx.fillText(lbl, lx, ly);
        }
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
      ctx.fillStyle = 'rgba(11,17,20,0.88)';
      const boxW = Math.min(w - 24, 360), boxH = 44, bx = (w - boxW) / 2, by = 10;
      ctx.fillRect(bx, by, boxW, boxH);
      ctx.strokeStyle = '#2a3b40';
      ctx.lineWidth = 1;
      ctx.strokeRect(bx, by, boxW, boxH);
      ctx.fillStyle = '#eef4ed';
      ctx.textAlign = 'center';
      ctx.font = '600 13px "Space Grotesk",monospace';
      ctx.fillText(`${displayLabel(p, badgeCode)}  (${sgn})`, w / 2, by + 18);
      ctx.fillStyle = '#a2b4b8';
      ctx.font = '11px "DM Sans",system-ui';
      const noteText = (p.id === '3f' && usePlate2Labels4Q && q.label3)
        ? `${q.note} · 3Q canonical: ${q.label3}`
        : (q.note || `Observable code ${badgeCode}`);
      ctx.fillText(noteText, w / 2, by + 35);
      ctx.restore();
    } else if (isSparseCenter) {
      ctx.fillStyle = '#eef4ed';
      ctx.textAlign = 'center';
      ctx.font = '500 22px "Space Grotesk",system-ui';
      ctx.fillText(fmt(ov ? count : model.violations), w / 2, h / 2 - 4);
      ctx.fillStyle = '#a2b4b8';
      ctx.font = '9.5px "Space Grotesk",system-ui';
      ctx.fillText(ov ? 'OVERLAY VIOLATIONS' : 'VIOLATED CONTEXTS', w / 2, h / 2 + 15);
    }

    $('draw-count').textContent = selected !== null
      ? `${fmt(count)} violations touch ${displayLabel(p, selected)}`
      : `${fmt(indices.length)} of ${fmt(count)} ${ov ? 'overlay ' : ''}violations drawn`;
  }

  function hitTest(clientX, clientY) {
    const r = $('graph').getBoundingClientRect(), x = clientX - r.left, y = clientY - r.top;
    if (layoutState && layoutState.kind === 'saniga-ovoid-ag23') {
      for (const nd of layoutState.agNodes) {
        if (Math.abs(x - nd.x) <= 27 && Math.abs(y - nd.y) <= 15) {
          return { point: { v: nd.v, x: nd.x, y: nd.y }, panel: null };
        }
      }
      let nearest = null, dist = 64;
      for (const q of layoutState.ppigPane.positions) {
        if (!q) continue;
        const dd = (q.x - x) ** 2 + (q.y - y) ** 2;
        if (dd < dist) { dist = dd; nearest = q; }
      }
      return { point: nearest, panel: null };
    }
    if (layoutState && layoutState.kind === 'saniga-octad-plate') {
      let bestPanel = null;
      let bestPoint = null;
      let bestDist = 49;
      for (const panel of layoutState.panels) {
        if (Math.hypot(x - panel.cx, y - panel.cy) <= panel.R * 1.12) bestPanel = panel;
        for (const q of panel.layout.positions) {
          if (!q) continue;
          const dd = (q.x - x) ** 2 + (q.y - y) ** 2;
          if (dd < bestDist) { bestDist = dd; bestPoint = q; }
        }
      }
      return { point: bestPoint, panel: bestPanel };
    }
    let nearest = null, dist = 121;
    for (const q of positions) {
      if (!q) continue;
      const dd = (q.x - x) ** 2 + (q.y - y) ** 2;
      if (dd < dist) { dist = dd; nearest = q; }
    }
    return { point: nearest, panel: null };
  }

  $('graph').addEventListener('mousemove', e => {
    const { point, panel } = hitTest(e.clientX, e.clientY);
    const next = point ? point.v : null;
    const nextPanel = panel ? panel.id : null;
    if (next !== hovered || nextPanel !== hoveredPanel) {
      hovered = next;
      hoveredPanel = nextPanel;
      draw();
    }
  });
  $('graph').addEventListener('mouseleave', () => {
    if (hovered !== null || hoveredPanel !== null) {
      hovered = null;
      hoveredPanel = null;
      draw();
    }
  });
  $('graph').addEventListener('click', e => {
    const { point, panel } = hitTest(e.clientX, e.clientY);
    if (layoutState && layoutState.kind === 'saniga-octad-plate' && panel) {
      // Clicking one of the 9 miniature PPIG panels zooms into Single PPIG mode with that troily/center active!
      layoutMode = 'saniga';
      overlayMode = (panel.id === 'center' && model.profile.id === '4oct') ? 'all' : panel.id;
      syncLayoutControl();
      buildOverlayBar();
      update();
      announce(`Focused PPIG view on ${panel.label === 'YZYZ' ? 'Center Pole YZYZ' : `Troily ${panel.label}⊥`}.`);
      return;
    }
    if (point) {
      selected = point.v;
      model.flip(selected);
      announce(`Flipped ${displayLabel(model.profile, selected)}. Click empty space to show all contexts.`);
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
      const label = layoutMode === 'ovoid-ag23' ? 'Saniga 960-Ovoid AG(2,3) Splits (4ov-ag23)' : (layoutMode === 'octad-plate' ? 'Saniga 9-PPIG Octad Plate (Plate 3)' : (layoutMode === 'saniga' ? 'Saniga Geometry' : 'Circular'));
      announce(`Switched visualization layout to ${label}.`);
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
