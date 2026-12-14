import FRegularity.Completion.FRegPaperFrobeniusCompletion
import FRegularity.Construction.FRegPaperCM
import FRegularity.Completion.FRegPaperCompletedDimension
import Mathlib.RingTheory.Regular.Flat

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace FRegularity.PaperCM
open IsLocalRing
open RingTheory.Sequence

section Generic
variable {R : Type*} [CommRing R] [IsLocalRing R]

noncomputable def liftLocalSequence (rs : List R) : List (AdicCompletion (maximalIdeal R) R) :=
  rs.map (AdicCompletion.of (maximalIdeal R) R)

theorem liftLocalSequence_isRegular [Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R)]
    (rs : List R) (hrs : RingTheory.Sequence.IsRegular R rs) :
    RingTheory.Sequence.IsRegular (AdicCompletion (maximalIdeal R) R) (liftLocalSequence rs) := by
  have h : RingTheory.Sequence.IsRegular (AdicCompletion (maximalIdeal R) R)
      (rs.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) := hrs.of_faithfullyFlat
  have hmap : (algebraMap R (AdicCompletion (maximalIdeal R) R) :
      R → AdicCompletion (maximalIdeal R) R) = AdicCompletion.of (maximalIdeal R) R := by
    funext u
    simp [AdicCompletion.algebraMap_apply]
  rw [hmap] at h
  exact h

theorem liftLocalSequence_length (rs : List R) :
    (liftLocalSequence rs).length = rs.length := by simp [liftLocalSequence]
end Generic

set_option backward.isDefEq.respectTransparency false in
noncomputable def liftVertexSequence (p : ℕ) [Fact p.Prime] (rs : List (InterpolationClosedRing p)) :
    List (InterpolationVertexCompletion p) :=
  @liftLocalSequence (InterpolationClosedRing p) _ _ rs

set_option backward.isDefEq.respectTransparency false in
theorem liftVertexSequence_isRegular (p : ℕ) [Fact p.Prime] (rs : List (InterpolationClosedRing p))
    (hrs : RingTheory.Sequence.IsRegular (InterpolationClosedRing p) rs) :
    RingTheory.Sequence.IsRegular (InterpolationVertexCompletion p) (liftVertexSequence p rs) := by
  let _ : Module.FaithfullyFlat (InterpolationClosedRing p) (InterpolationVertexCompletion p) :=
    faithfullyFlat_interpolationVertexCompletion p
  exact @liftLocalSequence_isRegular (InterpolationClosedRing p) _ _ _ rs hrs

theorem liftVertexSequence_length (p : ℕ) [Fact p.Prime] (rs : List (InterpolationClosedRing p)) :
    (liftVertexSequence p rs).length = rs.length :=
  @liftLocalSequence_length (InterpolationClosedRing p) _ _ rs

/-- The four explicit parameters remain regular in the completed interpolation stalk. -/
theorem completed_parameter_isRegular (p : ℕ) [Fact p.Prime] :
    RingTheory.Sequence.IsRegular (InterpolationVertexCompletion p)
      (liftVertexSequence p (vertexParameterSequence (interpolationCoefficientParameter p))) :=
  liftVertexSequence_isRegular p _
    (vertexParameterSequence_isRegular _ (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p))

/-- An explicit full-length regular sequence certifies that the completed stalk is Cohen--Macaulay. -/
theorem completed_parameter_certificate (p : ℕ) [Fact p.Prime] :
    ∃ rs : List (InterpolationVertexCompletion p), rs.length = 4 ∧
      RingTheory.Sequence.IsRegular (InterpolationVertexCompletion p) rs ∧
      ringKrullDim (InterpolationVertexCompletion p) = 4 :=
  ⟨liftVertexSequence p (vertexParameterSequence (interpolationCoefficientParameter p)),
    (liftVertexSequence_length p _).trans rfl, completed_parameter_isRegular p,
    completedVertex_dimension p⟩

#print axioms liftLocalSequence_isRegular
#print axioms liftVertexSequence_isRegular
#print axioms liftVertexSequence_length
#print axioms completed_parameter_isRegular
#print axioms completed_parameter_certificate
end FRegularity.PaperCM
