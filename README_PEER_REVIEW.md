# Superfluid EM–Spacetime — Peer-Review Bundle

## Abstract
This bundle contains a machine-checked Lean 4.37.1 formalization (core library only, no Mathlib, exact rational arithmetic) of the **mathematical** core of the superfluid electromagnetism–spacetime framework, together with the earlier SymPy audit program, its tests, and three audited figures. Lean certifies exact algebraic identities, inequalities and counterexamples. It does **not** decide whether the physical universe is such a condensate; that is an empirical question, listed as open below.

## Verification summary
- Lean: version 4.37.1 (commit 6be762c4573d), run with `--threads=1`
- Compile exit code: 0; 42 theorems (including helper lemmas)
- Placeholder scan: 0 sorry, 0 admit, 0 custom axioms
- #print axioms: only the standard Lean axioms propext, Classical.choice, Quot.sound; the five Nat dimension theorems depend on no axioms
- SHA-256 of SuperfluidEMSpacetime.lean: 15e1703ffac0fe088c105213c963b38a9cc27f4b0b6a04d70de045871bb2df90
- Hector CausalTruthLedger: seq 12, tier formal_prover, verifier lean4-v4.37.1, chain hash 07748c910f052b8bc7034103f8de0bd85e0cb83b55186d6591e7f0dc3e56cac9; chain 12/12 intact, 12/12 ML-DSA-65 signatures verified

## What is proved / disproved / open

| Status | Statement | Evidence |
|---|---|---|
| Proved (Lean) | Relativistic P(X) causality: X>0, P_X>0, P_XX≥0 ⇒ 0 < c_s² ≤ 1; canonical P=X ⇒ c_s²=1; power law Xⁿ ⇒ c_s² = 1/(2n−1) | sound_speed_causality, sound_speed_canonical, sound_speed_power_law |
| Proved (Lean) | Acoustic metric: inverse identity (16 entries), det G = −ρ⁴/c_s² < 0, horizon G₀₀=0 ⇔ v² = c_s² | acoustic_inverse, acoustic_determinant, acoustic_lorentzian, acoustic_horizon |
| Proved (Lean) | 5D Kaluza–Klein (diagonal 4D metric): inverse (25 entries), det g₅ = φ² d₀d₁d₂d₃ | kk5_inverse, kk5_determinant |
| Proved (Lean) | Maxwell Bianchi identity; SU(2) Yang–Mills Bianchi identity via Jacobi; g=0 reduces to Abelian Maxwell | maxwell_bianchi, su2_jacobi, yang_mills_bianchi, yang_mills_abelian_limit |
| Proved (Lean) | Painlevé–Gullstrand ↔ Schwarzschild with dt_PG = dt_S + u/(f·c) dr; PPN Δφ(γ=1) = 2 Δφ(γ=0); 1.7512″ = 2 × 0.8756″ | pg_schwarzschild_equivalence, pg_schwarzschild_cleared, ppn_gr_twice_newtonian, solar_limb_deflection_ratio |
| Proved (Lean) | Volovik Weyl dispersion H(k)² = \|k\|² I₂; Witten 4+4+2+1 = 11; 5 = 2+2+1 | weyl_dispersion, witten_11d, kk5_graviton_dof |
| Disproved (Lean) | Bogoliubov UV branch is superluminal: ω² > c_s²k² for c_s, ξ, k > 0 | bogoliubov_superluminal |
| Disproved (Lean) | Unhidden CMB preferred frame: β² > 10⁻⁶ = 10¹¹·10⁻¹⁷, ratio > 10¹¹ | cmb_beta_sq_gt, cmb_exceeds_cavity_bound, cmb_ratio_gt_1e11 |
| Disproved (Lean) | PG shift written without the 1/c factor (counterexample, residual 3/4 at c=2) | pg_shift_requires_inverse_c |
| Disproved (Lean) | Constant-c_s steady PG inflow: ρ²r³ = C²/(2GM), i.e. ρ ∝ r^(−3/2), non-constant conformal factor | pg_continuity_conformal_scaling |
| Disproved (Lean, count only) | Single U(1) generator count 1 < 8+3+1 = 12 | single_u1_insufficient, sm_gauge_boson_count |
| Disproved (prior audit, not Lean) | Weinberg–Witten 4D scalar condensate → massless spin-2 obstruction | Earlier analytic/SymPy audit; not formalized in Lean |
| Open | UV healing-length window ξ ∈ [1.62×10⁻³⁵ m, 1.75×10⁻²⁷ m]; CTA / IceCube-Gen2 dispersion | Experiment |
| Open | Galactic superfluid dark-matter lensing signatures | Observation |
| Open | Cosmological constant cancellation; fermion masses and 3-generation Yukawa hierarchy | Open theory |
| Open | Whether the universe physically is this condensate | Experiment |

### Scope notes (also in VERIFIED_RECEIPT.json)
- The 5D KK inverse/determinant are proved for a diagonal 4D metric diag(d₀..d₃).
- The PG shift is proved with the dimensionally consistent factor 1/c; the literal shift without 1/c is refuted by a counterexample.
- The CMB statement "10⁻⁶ > 10¹¹·10⁻¹⁷" would be false as a strict inequality (they are equal); the proved chain is β² > 10⁻⁶ = 10¹¹·10⁻¹⁷ and β²/10⁻¹⁷ > 10¹¹.

## Files
- SuperfluidEMSpacetime.lean — Lean 4.37.1 formalization
- VERIFIED_RECEIPT.json — hash, version, theorem list, axiom audit, ledger record
- superfluid_em_spacetime.py, test_superfluid_em_spacetime.py — SymPy audit and pytest suite
- superfluid_em_lean_peer_review.png — Lean peer-review graphic (this audit)
- superfluid_em_proves_disproves.png, superfluid_em_spacetime_audit.png — earlier audit figures
- SHA256SUMS — checksums of every file above

## Reproduction
~~~bash
# Lean 4.37.1 (side-by-side toolchain, single-threaded)
cd /home/dark/hector-peer-review/superfluid-em-spacetime
~/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean --version
~/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean --threads=1 SuperfluidEMSpacetime.lean; echo "exit=$?"
sha256sum SuperfluidEMSpacetime.lean   # expect 15e1703f...2df90

# SymPy audit tests (run from /opt/apps/hector_rns so the hector_rns package resolves)
cd /opt/apps/hector_rns
.venv/bin/python3 -m pytest -q /home/dark/hector-peer-review/superfluid-em-spacetime/test_superfluid_em_spacetime.py

# Bundle integrity
cd /home/dark/hector-peer-review/superfluid-em-spacetime && sha256sum -c SHA256SUMS
~~~
