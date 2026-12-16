import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

open AlgebraicTopology Manifold
open scoped ContDiff Manifold

abbrev P37145 := {z : Fin 3 → ℂ //
  (z 0)^2 + (z 1)^3 + (z 2)^5 = 0 ∧ ∑ i, ‖z i‖^2 = 1}

noncomputable def group37145 (R : Type) [CommRing R] (X : TopCat.{0}) (j : ℕ) :
    ModuleCat.{0} R :=
  ((singularHomologyFunctor (ModuleCat R) j).obj (ModuleCat.of R R)).obj X

def pattern37145 (R : Type) [CommRing R] (X : TopCat.{0}) (D : Set ℕ) : Prop :=
  ∀ j, (j ∈ D → Nonempty (group37145 R X j ≃ₗ[R] R)) ∧
    (j ∉ D → Subsingleton (group37145 R X j))

def fills37145 (R : Type) [CommRing R] (X : TopCat.{0}) : Prop :=
  ∃ W : TopCat.{0}, T2Space W ∧ SecondCountableTopology W ∧ CompactSpace W ∧
    pattern37145 R W {0} ∧
    ∃ a : ChartedSpace (EuclideanHalfSpace 4) W,
      letI := a
      IsManifold (𝓡∂ 4) ∞ W ∧ Nonempty (↥((𝓡∂ 4).boundary W) ≃ₜ X)

def wishpool_target_prop : Prop :=
  ¬ fills37145 ℤ (TopCat.of P37145)