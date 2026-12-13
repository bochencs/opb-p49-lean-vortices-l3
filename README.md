# Critical-coupling vortices on the plane

Lean 4.35.0 formalization of five results for smooth Abelian Higgs fields on the plane. The construction of a degree-one vortex includes the singular endpoint of the radial equations, decay at infinity, and finite energy.

| Declaration | Local proof check | Weight |
|---|---|---:|
| `bogomolny_identity` | Passed | 8 |
| `flux_quantization` | Passed | 12 |
| `energy_bound` | Passed | 20 |
| `saturation_iff` | Passed | 15 |
| `radial_vortex` | Passed | 20 |
| `prescribed_zeros` | Open | 25 |

The five checked proofs total **75/100 weight**, corresponding to **L3, 50/100 points** under the published scoring formula. These are local results. The remaining declaration has one `sorry` and is not used by the five proofs.

## Reproduce

Use the supplied Lean 4.35.0 project with its pinned Mathlib. Copy `submission/Solution.lean` into the project as `Solution.lean`, alongside the unchanged `Model.lean` and `Challenge.lean`. Run:

```sh
lake build Solution
lake env lean --stdin <<'EOF'
import Solution
#print axioms bogomolny_identity
#print axioms flux_quantization
#print axioms energy_bound
#print axioms saturation_iff
#print axioms radial_vortex
EOF
```

`Proof.md` describes the arguments. `axiom_check.txt` records the type and dependency checks. `log.md` lists the validation milestones.
