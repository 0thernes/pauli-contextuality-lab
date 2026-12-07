# Roadmap

This roadmap follows the release discipline in the Defensible Independent AI Research Playbook v1.3: each milestone ships only after the previous milestone passes mechanical and editorial checks.

## Completed in `v2.3.0`–`v3.7.0` (2026-11-24 – 2026-12-07)

- Unified four scattered Pauli/Hoggar/Mermin repositories (`hoggar-bound-lab`, `hoggar-bound`, `contextuality-tensor-lab`, `contextuality-evidence-lab`) into one Lean 4.35.0 + Mathlib v4.35.0 workspace with deduplicated `third_party/` stack.
- Adopted open licensing (`Apache-2.0` code + `CC-BY-4.0` papers/docs) and accurate independent-researcher attribution (`Alexander S. Donahue`, ORCID `0009-0006-8168-9648`), removing premature LLC claims.
- Formalized 100% of Track 2 (`ContextualityTensor/GeneralTheory.lean`, Eqs. 1–16) and Track 1 Theorems 23–27 (`TrialityResiduals.lean`, `PGRigidity.lean`, `DesarguesQuasiQuadric.lean`, `OctadOvoidQuadrics.lean`, `OctadExact308.lean` closing the octad-of-8-troilies bracket `[303, 308]` to the exact universal integer `308`, and `OvoidSplits960.lean` classifying all `960` ovoids of $Q^+(7,2)$ under all `2,880` balanced `2+2` splits with pole rigidity, universal `AG(2,3)` embedding, Zero-Two Gap `[760, 192, 0, 8]`, `3:27:9:1` taxonomy, `13` $B_4$-orbits, all `8` triple-grid ovoids with `4`-line `YYYY`-pencil & two complementary 4-ovoid spreads, and the universal `16×16` complex `Cl_9` identity `H_O^2 = 9 I_16`, responding to M. Saniga's Nov–Dec 2026 correspondence, plus his interactive Conwell-heptad, 15-fold `PPIG`, Octad, 9-quadric, and synchronized `4ov-ag23` split layouts in `/independent-review/`) alongside full Track 1/3 libraries (`287` explicit `#print axioms` + `3,070` exhaustively audited kernel theorems across `71` `.lean` files, `21` clean Batteries linter modules, `34`-target 6-kernel comparator, `14` non-vacuity witnesses + `13` perturbed-bound refutations, live CI tamper-injection negative gate, `35`-node / `283`-declaration Lean Blueprint, `15`-engine C11 ASan/UBSan including `w15_verify.c`, and `7/7` AST mutation suite).
- Upgraded to Build Standard v1.2.0 (`100.0%`, `68/68`, 10 finding classes, JSON Schema-validated `repo.yaml`, SHA-256-verified `gitleaks` + `osv-scanner`) and Playbook v1.3: DigiCert RFC 3161 TSA + 3-calendar OpenTimestamps (`data/MANIFEST.sha256.{tsr,ots}`, OpenSSL X.509 verified in CI), permanent Software Heritage SWHIDs, draft-labeled `docs/submission-packet.md`, automated clean-clone replication receipt, `ERRATA.md`, 1,900-problem Mega-Atlas cross-reference, CRediT/COI disclosures across all 4 manuscripts (`0.00 pt` overfull hboxes), GFM Markdown table pipe-escaping guards, and SLSA release attestations.

## Next Milestones (Strict Release Order)

1. **External mathematician correspondence & review (Saniga / Muller / Holweck / Giorgetti / Kelleher):** Review and dispatch the drafts in `docs/submission-packet.md`; log all mathematical feedback and errata transparently.
2. **Independent clean-machine human replication:** Obtain at least one external human clean-clone build (`lake exe cache get && lake build`, `lake comparator --paranoid`, `just reproduce`) and record it in `REPLICATION.md` alongside our automated clean-clone check.
3. **Human line-by-line statement fidelity sign-off:** Review every row of `docs/statement-fidelity.md` using the checklist in `docs/submission-packet.md` and flip `human_line_by_line_review_recorded: true` in `formalization.yaml` only once actually completed.
4. **External archival identifiers & registry submission:**
   - Software Heritage archival save completed (`swh:1:snp:3fe35fc5ec992fb8794d4933aa920e2e38bc9e0a` at `v3.6.0`; refreshed on each tagged release).
   - Zenodo concept DOI (only after explicit author verification of Zenodo's April 2026 generative-AI depositor policy) or **OSF Preprints** DOI fallback (Playbook v1.3 H13; HAL requires a formal affiliation and cannot delete accepted deposits).
   - Palomar Registry submission (after migrating remaining non-`Evidence` `.lean` files and `Challenge.lean`/`Solution.lean` to Lean 4.35 `module` headers; draft payload in `docs/submission-packet.md`).
   - Update ORCID `0009-0006-8168-9648` via minted DOI (not self-assertion).
5. **Lean community & journal venues:**
   - Extract small, self-contained helper lemmas (finite-field quadratic forms, symplectic transvections, exact integer moment inequalities) for hand-reviewed Mathlib PRs under `Apache-2.0` (following Mathlib's human-written PR/Zulip prose rules).
   - Prepare peer-reviewed journal submissions (*Quantum*, *Journal of Formalized Reasoning*, or *J. Phys. A*) and arXiv `quant-ph` once an active category endorser reviews the manuscript.
   - Only after all steps above are settled: optional discoverability mirror on `ai.viXra.org` linking back to the canonical DOI, ORCID, GitHub repo, and Blueprint.
