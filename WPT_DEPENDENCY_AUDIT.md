# WPT dependency audit

Audit date: 2026-09-09. The original sibling `/Volumes/Extreme Pro/Lean/wpt`
was inspected read-only. No WPT convergence, division, coefficient, analytic-unit,
or neighborhood infrastructure is reimplemented in this project.

## Source and immutable pin

- Source repository: <https://github.com/BochaoKong/classical-complex-wpt.git>.
- Original sibling HEAD and submitted dependency pin:
  `b4a7273fe5c9752753c52e10494097569089642d`.
- `git -C ../wpt status --porcelain=v1` returned no output during this audit.
  Thus the inspected tracked source snapshot was clean. Cached build files
  were present in its ignored `.lake` tree.
- Lean: `leanprover/lean4:v4.32.0`.
- Resolved Mathlib commit:
  `81a5d257c8e410db227a6665ed08f64fea08e997`.
- License: Apache-2.0, retained in the dependency's `LICENSE`.
- No compatibility changes to WPT were needed.
- The new project's single `lakefile.toml` uses the public Git URL and full
  commit, not an external sibling path. Development caches were staged into
  the new project's ignored `.lake`; final clean-checkout verification must
  restore sources from committed immutable pins.

The sibling's own `VERIFICATION.md` reports a successful full build,
Comparator, NanoDa and Linux clean-checkout run at its stated historical
source snapshot. Those are upstream records, not a new execution of those
checks for this project or an assertion that every upstream historical run
used the current dependency commit.

## Actual compiled interface

`ClassicalComplexWPT.Basic` defines:

```lean
abbrev Base (n : ℕ) := Fin n → ℂ
abbrev Ambient (n : ℕ) := Base n × ℂ
def lastSlice (f : Ambient n → ℂ) : ℂ → ℂ := fun w ↦ f (0, w)
```

`ExactOrderInLastVariable f d` means that all iterated derivatives below `d`
of `lastSlice f` vanish at zero, and the derivative of order `d` does not.
`IsWeierstrassPreparation f d a u` asserts analytic lower coefficients
`a : Fin d → Base n → ℂ`, all vanishing at the parameter origin, an analytic
unit `u : Ambient n → ℂ` nonzero at the ambient origin, and the eventual
identity

```lean
f =ᶠ[𝓝 0] fun x ↦ u x *
  (x.2 ^ d + ∑ i : Fin d, a i x.1 * x.2 ^ (i : ℕ))
```

`import ClassicalComplexWPT.Main` exports the verified declarations:

```lean
ClassicalComplexWPT.classicalComplexWeierstrassPreparation
ClassicalComplexWPT.exists_open_preparation_neighborhood
ClassicalComplexWPT.exists_isWeierstrassPreparation
```

The first returns preparation and uniqueness of coefficient/unit germs. The
second returns the same preparation on an actual open neighborhood containing
zero, with pointwise nonzero unit and pointwise factorization. The third is
the existence half used directly by the adapter.

Before relying on these names, the following minimal consumer was successfully
checked from the **new** project with `lake env lean`:

```lean
import ClassicalComplexWPT.Main
#check ClassicalComplexWPT.exists_open_preparation_neighborhood
#print axioms ClassicalComplexWPT.classicalComplexWeierstrassPreparation
```

Its axiom output was exactly `[propext, Classical.choice, Quot.sound]`.
An initial attempt during concurrent cache staging failed because the
transitive `Plausible` object was not yet available; after cache staging the
same import check passed without a sibling-path environment override.

## New polynomial adapter

`PermutohedronCover/WPTBridge.lean` supplies a genuine polynomial application.
For `F : Polynomial ℂ`, a critical pair `(p,v)`, and parameter coefficient `c`,
it centers the original family as

```text
f(t,w) = F(p+w) + c·(v+t₀),   t : Fin 1 → ℂ.
```

The following assumptions are explicit:

```text
F(p)+c·v=0,   F′(p)=0,   F″(p)≠0.
```

`analyticAt_centeredPolynomialFamily` proves analyticity from polynomial
evaluation. `exactOrder_centeredPolynomialFamily` proves exact order two
from those ordinary polynomial derivative assumptions. The proof then
invokes upstream WPT with parameter dimension one and distinguished degree
two. `exists_quadratic_preparation` translates the witnesses back to the
original `(z,y)` coordinates.

`exists_quadratic_ramification_model`, additionally assuming `c≠0`, proves
the existence of analytic `b`, `β`, and `g` and an open neighborhood `s` of
`(p,v)` such that

```text
F(z)+c·y = ((z-p+b(y)/2)²-β(y))·g(z,y),
b(v)=β(v)=0,
g(z,y)≠0 on s,
β′(v)=-c/g(p,v)≠0.
```

The discriminant derivative is derived by restricting the actual WPT
factorization to `z=p` and differentiating its analytic functions. It is not
an assumed property of a formal quadratic factor.

`exists_signed_quadratic_ramification_model` specializes this to the paper's
coefficient `c=(-1)^n`, preserving its sign exactly.

The complete adapter was checked by
`lake env lean PermutohedronCover/WPTBridge.lean` (exit 0).
The focused target `lake build PermutohedronCover.WPTBridge` also passed
(2447 jobs, using the staged dependency caches). A subsequent `#print axioms`
check for all six quadratic-model declarations listed above returned exactly
`[propext, Classical.choice, Quot.sound]` for each.

Two further interfaces are compiled in the same module:

- `exists_simple_root_branch` applies upstream degree-one WPT at a
  noncritical root. It gives an actual analytic branch through that root,
  its eventual root identity, and an open neighborhood on which the original
  family vanishes **if and only if** the root coordinate equals this branch.
  It is valid at any parameter, including a critical value whose other roots
  are simple.
- `exists_analytic_local_inverse` is a small wrapper around Mathlib's
  `AnalyticAt.analyticAt_localInverse`. It returns an analytic local inverse
  for any analytic scalar function with nonzero derivative, with both
  eventual inverse identities. This converts the simple discriminant into
  an actual local analytic parameter coordinate.

After adding these interfaces, the focused Lake target passed again. An
expanded axiom audit covering every theorem in `WPTBridge.lean` (including
the exact-order-one helper, simple-root branch, and inverse wrapper) returned
exactly `[propext, Classical.choice, Quot.sound]` for all nine declarations.
The original sibling's porcelain Git status was checked again and remained
empty.

This adapter establishes the analytic quadratic model. It does not by itself
prove Claim 4: chart inversion, the root interchange along a small loop,
fixation of the remaining roots, transport, and identification with covering
path lifting are separate obligations in the monodromy development.

No theorem from the sibling Oka or Nullstellensatz developments was needed
for this adapter, so their dependency closures were not added or presumed.

## Integration into the completed local proof

The remaining local-model obligations described above are discharged in
`LocalBranchLifting.lean`, `EuclideanRamification.lean`,
`EuclideanLocalMonodromy.lean`, and `LocalMonodromy.lean`.
`MonodromyContracts.lean` exposes the resulting actual path-lifting theorem
in a Mathlib-only public statement. `FullMonodromy.lean` combines it with
the constructed finite meridian system and the infinity computation.
These modules compile, and the public theorem's actual axiom closure is
exactly the standard three axioms. Final independent replay and fresh-source
restoration evidence is recorded separately in `VERIFICATION.md`.

The dependency itself also exports generic modules named `Challenge` and
`Solution`. The consumer therefore uses the unique verification entry points
`PermutohedronChallenge` and `PermutohedronSolution`; no upstream source or
module was renamed or changed, and no search-path override is required.
