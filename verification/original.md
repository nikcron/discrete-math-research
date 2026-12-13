# Replaying the original Green 69 input

[PR 286368](https://github.com/lefttosolve2/open-math-agents/pull/286368) by **@CongressionalInsights** is the source of the qualitative Lean proof. The main release verifies the revised version with the same exact statement. This page documents the separate experiment with the unmodified original. There is no need to run both experiments to use the corollaries.

Use a built Left to Solve checkout at [c47bc233](https://github.com/lefttosolve2/open-math-agents/tree/c47bc233574f7070eccc9a8f536cc9d6908cde48), with the Formal Conjectures checkout in its standard `.oma/formal-conjectures` directory and the Green 69 module built. In particular the supplemental replay checks the hashes of that checkout's `tools/lint.py` and `tools/oma_guard.lean`. From the research archive root, supply that checkout as `OMA`.

```sh
OMA=/path/to/open-math-agents
D=$(mktemp -d)
curl -fLSs 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/e99138c368bd7b6702ca6484add575ac438770d2/proofs/Green69.green_69.lean' -o "$D/Original.lean"
python3 -I green69/verify-profile.py "$OMA" "$D/Original.lean"
```

[The supplemental script](../green69/verify-profile.py) checks the source hash before compiling. It first runs [the original proof replay](../green69/verify-candidate.py) and then checks the four profile modules. Only the original proof is needed for the latter script by itself. The supplemental scripts do not use the project submission route.

| Original input | Value |
| --- | --- |
| Git blob | `99739c9e8f50dfdf55044464657034aebcc0faee` |
| SHA-256 | `4354f0ee22b3fbff4011ffc3fb82ef7304b04d7ae563eb276e5736c4bd5784cb` |
| File size | 3,143,936 bytes |
| Statement guard | `#oma_guard proof OMA.solution @Green69.green_69` |

[Original proof log](../green69/candidate-audit.log) and [original profile log](../green69/profile-audit.log) record the historical trials. The latter used the same proofs and a shorter header comment in `ProfileFromGreen.lean`, SHA-256 `8cb29e5491f358e9c155dc8a1ba3a3831bf88dc2288e5d95b07b71a8f2c135fc`. The current header distinguishes the two experiments.

The code check (`lint.py --code`) and mathematical checks on this source passed locally. The standard size check rejected the file at the 512 KiB limit. The replay is independent of the project's eligibility and merge decisions.
