# Superfluid EM–Spacetime — Lean 4.37.1 Formalization and Peer-Review Package

Machine-checked Lean 4.37.1 formalization (core library only, exact rational arithmetic) of the mathematical core of the superfluid electromagnetism–spacetime framework: **42 theorems and lemmas, 0 sorry, 0 admit, 0 custom axioms**.

- Bundle description, status table and reproduction: [README_PEER_REVIEW.md](README_PEER_REVIEW.md)
- Preprint (LaTeX + PDF): [paper/](paper/)
- Peer-review web page: [docs/index.html](docs/index.html)
- Verification receipt: [VERIFIED_RECEIPT.json](VERIFIED_RECEIPT.json)
- SHA-256 of `SuperfluidEMSpacetime.lean`: `15e1703ffac0fe088c105213c963b38a9cc27f4b0b6a04d70de045871bb2df90`

Lean certifies exact algebraic identities, inequalities and counterexamples only; it does not decide whether the physical universe is such a condensate.

`hector_rns/` is a minimal shim so the test import `from hector_rns import superfluid_em_spacetime` resolves; it holds a byte-identical copy of the audited module. CI (`.github/workflows/verify-lean.yml`) installs Lean 4.37.1, compiles the proof single-threaded, scans for `sorry`/`admit`/`axiom`, audits `#print axioms`, runs the pytest suite and checks `SHA256SUMS`.

## License
Text, figures and Lean source: CC-BY-4.0. Python audit program and tests: MIT. See [LICENSE](LICENSE).
