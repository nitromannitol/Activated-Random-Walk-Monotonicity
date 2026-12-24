# Activated random walk: monotonicity and the infinite-volume limit, in Lean 4

[![CI](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/comparator.yml)

**This formalization now lives in [ARW-Critical](https://github.com/nitromannitol/ARW-Critical), in
[`lean/arw-monotonicity`](https://github.com/nitromannitol/ARW-Critical/tree/main/lean/arw-monotonicity).**
The statements, the build instructions, the credit and further changes are there.

For every dimension `d ≥ 1` and sleep rate `λ > 0`, it proves that the laws of activated random walk obtained from one
active particle on every site of a finite set `V ⊂ ℤ^d`, with particles removed when they leave `V`, increase
stochastically with `V`, and that they converge on every finite window, as `V` grows to `ℤ^d`, to a translation
invariant law.

The files of this repository stay as they are, so that commits which other projects refer to remain available.

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has yet compared the Lean statements with the papers.

Licence: Apache 2.0, see `LICENSE`.
