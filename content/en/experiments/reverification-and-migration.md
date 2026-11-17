## Question

Can the committed certificates, language-inclusion decisions and regression tests be reproduced independently on another machine, in another environment? Can the Sage environment needed for large-scale scans be set up on a new server?

## Method

- **2026-09-04, research environment**: recheck the repository state (`main` and `origin/main` both at `f71e720`), and run the certificate hash check, the independent checker, the regeneration of the language inclusion, the 19 Sage tests and the website checks / build.
- **2026-09-05, another research environment** (374 CPUs, about 1.5 TiB of memory): initialize the workspace; transfer the source packages of Sage 10.9 and Python 3.12.11 (direct outside connections timed out) and build from source with an idempotent installation script; fix two build problems (setuptools needs `SETUPTOOLS_USE_DISTUTILS=local`; the missing outside download of `rpds_py-0.30.0` was replaced by a pre-staged dependency package); move the project in and rerun all checks; redact sensitive information from the build logs.

## Scale and parameters

2 certificates, 19 tests (5 test files), website content checks (9 QAs, 7 papers, 883 formulas).

## Result

- Both rechecks pass: certificate SHA-256 OK; the checker confirms 23 roots, 174 states, 408 transitions, 30,276 pair nodes, 112,744 pair edges, and that a seventh deletion is unreachable; the regenerated language inclusion has no diff (126 / 127 product states, `proved_for_all_lengths`); the 19 tests pass.
- Sage was built successfully in `core/sage-10.9`, and the stable endpoint `sage` points to it; smoke test: `CoxeterGroup(['A',2])` has order 6. All later large-scale scans were done on this machine.
- The environment configuration and the initialization steps have been saved to the internal archive.
- When this list was compiled on 2026-10-15, the checker and the hash check were run again, read-only, with the same results.

## Conclusions and limitations

- This shows that the artifacts of [[example-5-3-certificate]] and [[sandwich-language-certificate]] can be reproduced across machines; the tests of [[exact-verifier]] pass in the new environment.
- This entry is a record of environments and reproduction; it produces no new mathematical conclusion.
- The remote Gitea lacked credentials in the non-interactive environment, so the synchronization state of 09-04 is taken from the locally cached `origin/main`.

## Reproduction

```bash
cd research
(cd certificates && sha256sum -c SHA256SUMS)
python3 sagecode/check_finite_state_certificate.py
python3 sagecode/sandwich_automaton_certificate.py && git diff --stat certificates/
sage -python -m unittest discover -s tests -v
```

## Sources

- Main project `progress.md` 2026-09-04
- The environment project's progress records and migration report (internal archive; deployment identifiers not disclosed)
- Environment project `playground/verification-20260905-120801.log`, `playground/setup-sage-lusztig-20260905-113046.log`, `scripts/setup_sage_lusztig_env.sh`
- Environment initialization guide (internal archive)
