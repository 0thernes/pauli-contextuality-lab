'use strict';
const byId = id => document.getElementById(id);
let first = C3.witnesses[0].slice(), second = C3.witnesses[1].slice(), last = null;
let ppigLayout = null, ppigHover = null;
const sectionSet = new Set(C3.section);
const allQ135 = C3.section.concat(C3.outside);

function drawPpig() {
  const c = byId('ppig-c3');
  const L = globalThis.SANIGA_LAYOUTS;
  if (!c || !L) return;
  const rect = c.getBoundingClientRect(), dpr = window.devicePixelRatio || 1;
  const w = rect.width || 600, h = rect.height || 460;
  c.width = Math.round(w * dpr);
  c.height = Math.round(h * dpr);
  const ctx = c.getContext('2d');
  ctx.scale(dpr, dpr);
  ctx.clearRect(0, 0, w, h);

  ppigLayout = L.buildPpig4HLayout(allQ135, w, h);
  const negA = new Set(first), negB = new Set(second);

  // 30-gon perimeter + exact 75 interior chords framing the tangent-chord void
  ctx.save();
  ctx.strokeStyle = 'rgba(148,163,184,0.16)';
  ctx.lineWidth = 0.8;
  ctx.beginPath();
  ctx.arc(ppigLayout.cx, ppigLayout.cy, ppigLayout.R30, 0, Math.PI * 2);
  ctx.stroke();
  ctx.strokeStyle = 'rgba(148,163,184,0.12)';
  ctx.lineWidth = 0.65;
  for (const ch of ppigLayout.interiorChords) {
    ctx.beginPath();
    ctx.moveTo(ch.x1, ch.y1);
    ctx.lineTo(ch.x2, ch.y2);
    ctx.stroke();
  }
  ctx.restore();

  // Draw all 135 points of Q+(7,2)
  for (const q of ppigLayout.positions) {
    if (!q) continue;
    const inSec = sectionSet.has(q.v);
    const inA = negA.has(q.v), inB = negB.has(q.v), isPivot = q.v === C3.pivot;
    const isHov = ppigHover === q.v;
    const baseR = q.radius || 3.2;
    const rad = isHov ? baseR + 2.8 : (inA || inB || isPivot ? baseR + 1.5 : baseR);
    ctx.save();
    ctx.beginPath();
    ctx.arc(q.x, q.y, rad, 0, Math.PI * 2);
    if (inA && inB) {
      ctx.fillStyle = '#f472b6';
      ctx.fill();
    } else if (inA) {
      ctx.fillStyle = '#7ee5c2';
      ctx.fill();
    } else if (inB) {
      ctx.fillStyle = '#ffc787';
      ctx.fill();
    } else if (isPivot) {
      ctx.fillStyle = '#facc15';
      ctx.fill();
    } else if (inSec) {
      ctx.fillStyle = '#475569';
      ctx.fill();
    } else {
      ctx.fillStyle = '#081216';
      ctx.fill();
      ctx.strokeStyle = 'rgba(148,163,184,0.48)';
      ctx.lineWidth = 1.0;
      ctx.stroke();
    }
    if (isPivot || inA || inB || isHov) {
      ctx.strokeStyle = isPivot ? '#fef08a' : '#ffffff';
      ctx.lineWidth = isHov ? 2.0 : 1.3;
      ctx.stroke();
    }
    if ((inA || inB || isPivot) && w >= 380) {
      ctx.fillStyle = '#edf6f5';
      ctx.font = '700 8.5px ui-monospace,monospace';
      ctx.textAlign = 'center';
      ctx.fillText(C3.label(q.v), q.x, q.y - rad - 5);
    }
    ctx.restore();
  }

  // Center readout inside tangent-chord void
  ctx.save();
  ctx.fillStyle = '#edf6f5';
  ctx.textAlign = 'center';
  ctx.font = '700 13px system-ui,sans-serif';
  ctx.fillText('Q⁺(7,2)', ppigLayout.cx, ppigLayout.cy - 6);
  ctx.fillStyle = '#a4b9c2';
  ctx.font = '10px ui-monospace,monospace';
  ctx.fillText('71 H · 64 O', ppigLayout.cx, ppigLayout.cy + 10);
  ctx.restore();
}

function hitPpig(e) {
  const c = byId('ppig-c3');
  if (!c || !ppigLayout) return null;
  const r = c.getBoundingClientRect(), x = e.clientX - r.left, y = e.clientY - r.top;
  let best = null, bestD = 121;
  for (const q of ppigLayout.positions) {
    if (!q) continue;
    const dd = (q.x - x) ** 2 + (q.y - y) ** 2;
    if (dd < bestD) { bestD = dd; best = q; }
  }
  return best;
}

function renderSigns() {
  for (const [id, values] of [['signs-a', first], ['signs-b', second]]) {
    byId(id).replaceChildren(...values.slice().sort((a, b) => a - b).map(v => {
      const e = document.createElement('code');
      e.textContent = '−' + C3.label(v);
      return e;
    }));
  }
  byId('count-b').textContent = second.length + ' negative signs';
  byId('all-signs').replaceChildren(...C3.section.map(v => {
    const b = document.createElement('button');
    b.textContent = (second.includes(v) ? '−' : '+') + C3.label(v);
    b.className = second.includes(v) ? 'negative' : '';
    b.setAttribute('aria-pressed', String(second.includes(v)));
    b.onclick = () => { second = second.includes(v) ? second.filter(x => x !== v) : second.concat(v); invalidate(); };
    return b;
  }));
  drawPpig();
}

function invalidate() {
  last = null; renderSigns();
  byId('status').className = '';
  byId('status').textContent = 'Assignment changed. Run exact verification to check it.';
  for (const id of ['trace-a', 'trace-b']) byId(id).textContent = '—';
  for (const id of ['carrier-check', 'completion-check']) byId(id).textContent = 'Not checked';
  byId('polynomial').textContent = 'Run verification to compute.';
  byId('factor').hidden = true;
  byId('download').disabled = true;
}

async function run() {
  byId('run').disabled = true;
  byId('status').className = '';
  byId('status').textContent = 'Building both carriers and both completion matrices; checking exact integers…';
  await new Promise(resolve => setTimeout(resolve, 30));
  try {
    last = C3.compare(first, second);
    byId('trace-a').textContent = Number(last.a.completion_cubic_trace).toLocaleString();
    byId('trace-b').textContent = Number(last.b.completion_cubic_trace).toLocaleString();
    byId('carrier-check').textContent = last.same_carrier_polynomial ? 'Exactly equal' : 'Different';
    byId('completion-check').textContent = last.different_completion_trace ? 'Different — spectra cannot match' : 'Equal — this check is inconclusive';
    byId('status').className = last.status === 'certificate passes' ? 'pass' : 'fail';
    byId('status').textContent = last.status === 'certificate passes' ? 'PASS · Exact carrier cospectrality, different completion spectra.' : 'This assignment does not pass the counterexample certificate.';
    byId('polynomial').textContent = 'A: ' + last.a.characteristic_polynomial.join(', ') + '\nB: ' + last.b.characteristic_polynomial.join(', ');
    byId('factor').hidden = !(last.same_carrier_polynomial && JSON.stringify(last.a.characteristic_polynomial) === JSON.stringify(C3.coefficients));
    byId('download').disabled = false;
  } catch (e) {
    byId('status').className = 'fail';
    byId('status').textContent = 'Verification failed: ' + e.message;
  } finally {
    byId('run').disabled = false;
  }
}

const ppigCanvas = byId('ppig-c3');
if (ppigCanvas) {
  ppigCanvas.addEventListener('mousemove', e => {
    const q = hitPpig(e);
    const next = q ? q.v : null;
    if (next !== ppigHover) {
      ppigHover = next;
      drawPpig();
      const note = byId('ppig-status');
      if (note) {
        if (q) {
          const inSec = sectionSet.has(q.v);
          const lbl = C3.label(q.v);
          const sA = first.includes(q.v) ? '−1' : '+1';
          const sB = second.includes(q.v) ? '−1' : '+1';
          note.textContent = inSec
            ? `${lbl} (in carrier section H = ZIII⊥) · A: ${sA}, B: ${sB} · ${q.note} — click to flip in B.`
            : `${lbl} (outside point O = Q⁺(7,2) \\ H, anticommutes with ZIII) · ${q.note}`;
        } else {
          note.textContent = 'Hover any of the 135 observables of Q⁺(7,2) to inspect its PPIG coordinates; click any of the 71 carrier points in H = ZIII⊥ to toggle its sign in Assignment B.';
        }
      }
    }
  });
  ppigCanvas.addEventListener('mouseleave', () => {
    if (ppigHover !== null) { ppigHover = null; drawPpig(); }
  });
  ppigCanvas.addEventListener('click', e => {
    const q = hitPpig(e);
    if (q && sectionSet.has(q.v)) {
      second = second.includes(q.v) ? second.filter(x => x !== q.v) : second.concat(q.v);
      invalidate();
    }
  });
  window.addEventListener('resize', drawPpig);
}

byId('run').onclick = run;
byId('perturb').onclick = () => { second = second.includes(C3.pivot) ? second.filter(v => v !== C3.pivot) : second.concat(C3.pivot); invalidate(); };
byId('restore').onclick = () => { first = C3.witnesses[0].slice(); second = C3.witnesses[1].slice(); invalidate(); run(); };
byId('download').onclick = () => {
  if (!last) return;
  const u = URL.createObjectURL(new Blob([JSON.stringify(last, null, 2) + '\n'], { type: 'application/json' }));
  const a = document.createElement('a'); a.href = u; a.download = 'c3-exact-browser-certificate.json'; a.click();
  setTimeout(() => URL.revokeObjectURL(u), 1000);
};
renderSigns();
byId('download').disabled = true;
run();
