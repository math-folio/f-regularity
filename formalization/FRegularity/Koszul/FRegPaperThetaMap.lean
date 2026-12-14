module

public import FRegularity.Completion.FRegPaperCompletion

/-!
# The literal maps on Frobenius powers and the least stabilization index

The ambient-ideal representation used in `FRegPaperCompletion` is
identified with the kernel of a linear map between actual module
quotients. Here the variable r is one-based throughout. The ambient
ideal at offset k corresponds to r = k + 1.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperCompletion
variable {R : Type*} [CommRing R] (p e : ℕ) [ExpChar R p] (J : Ideal R) (x y z v : R)
local notation "FJ" => frobeniusPower p e J
local notation "Q" => parameters x y z v
local notation "b" => x * y * z * v
local notation "H" => parameters_step x y z v

/-- The denominator Q_(qr) J^[q] as an actual submodule of J^[q]. -/
def thetaDen (r : ℕ) : Submodule R FJ := Q (p^e*r) • (⊤ : Submodule R FJ)

/-- The source is this module at r=1, the target at the chosen r. -/
abbrev ThetaStage (r : ℕ) := FJ ⧸ thetaDen p e J x y z v r

theorem mem_thetaDen (r : ℕ) (a : FJ) :
    a ∈ thetaDen p e J x y z v r ↔ (a : R) ∈ frobeniusPower p e (Q r * J) := by
  rw [thetaDen, Submodule.mem_smul_top_iff, Ideal.smul_eq_mul, Nat.mul_comm (p^e),
    ← parameters_frobenius]
  unfold frobeniusPower
  rw [Ideal.map_mul]

local notation "M" => ThetaStage p e J x y z v
local notation "N" => thetaDen p e J x y z v
local notation "D" => frobeniusPower p e (Q 1 * J)
local notation "K" => thetaKernel p e J Q b

/-- On representatives, the multiplier lands in Q_(qr) J^[q] exactly
when the image in the ambient quotient is in the ambient kernel. -/
theorem thetaDen_mul_iff (r : ℕ) (hr : 1 ≤ r) (a : FJ) :
    (b) ^ (p^e * (r-1)) • a ∈ N r ↔
    Ideal.Quotient.mk D (a : R) ∈ K (r-1) := by
  rw [mem_thetaDen, mem_thetaKernel_iff H, and_iff_right a.property,
    Nat.sub_add_cancel hr, Nat.mul_comm (p^e), pow_mul]
  change ((b) ^ (r-1)) ^ (p^e) * (a : R) ∈ _ ↔ _
  rw [mul_comm _ (a : R)]

/-- Multiplication by b^(q(r−1)) on the indicated module quotients.
No tensor product of J has been identified with the ideal J^[q]. -/
def thetaMap (r : ℕ) (hr : 1 ≤ r) : M 1 →ₗ[R] M r :=
  (N 1).mapQ (N r) ((b) ^ (p^e * (r-1)) • LinearMap.id) (by
    intro a ha
    apply (thetaDen_mul_iff p e J x y z v r hr a).mpr
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_thetaDen p e J x y z v 1 a).mp ha)]
    exact Ideal.zero_mem _)

theorem thetaMap_mk (r : ℕ) (hr : 1 ≤ r) (a : FJ) :
    thetaMap p e J x y z v r hr ((N 1).mkQ a) =
      (N r).mkQ ((b) ^ (p^e * (r-1)) • a) := rfl

/-- The natural inclusion of the source into R/(Q₁ J)^[q]. -/
def thetaSource : M 1 →ₗ[R] (R ⧸ D) :=
  (N 1).liftQ ((D).mkQ.comp (FJ).subtype) (by
    intro a ha
    change Ideal.Quotient.mk D (a : R) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_thetaDen p e J x y z v 1 a).mp ha))

theorem thetaSource_mk (a : FJ) :
    thetaSource p e J x y z v ((N 1).mkQ a) =
      Ideal.Quotient.mk D (a : R) := rfl

theorem thetaSource_injective : Function.Injective (thetaSource p e J x y z v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨a,rfl⟩ := (N 1).mkQ_surjective u
  rw [thetaSource_mk, Ideal.Quotient.eq_zero_iff_mem] at hu
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_thetaDen]
  exact hu

local notation "Z" => thetaSource p e J x y z v
local notation "θ" => thetaMap p e J x y z v

theorem thetaMap_ker_iff (r : ℕ) (hr : 1 ≤ r) (u : M 1) :
    u ∈ LinearMap.ker (θ r hr) ↔ Z u ∈ K (r-1) := by
  obtain ⟨a,rfl⟩ := (N 1).mkQ_surjective u
  rw [LinearMap.mem_ker, thetaMap_mk, thetaSource_mk,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact thetaDen_mul_iff p e J x y z v r hr a

theorem thetaMap_ker_image (r : ℕ) (hr : 1 ≤ r) :
    Submodule.map Z (LinearMap.ker (θ r hr)) =
      (K (r-1)).restrictScalars R := by
  ext w
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (thetaMap_ker_iff p e J x y z v r hr u).mp hu
  · obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective w
    intro hw
    have hm := ((mem_thetaKernel_iff (p := p) (e := e) (J := J) (k := r-1)
      (a := a) H).mp hw).1
    exact ⟨(N 1).mkQ ⟨a,hm⟩,(thetaMap_ker_iff p e J x y z v r hr _).mpr hw,rfl⟩


theorem thetaMap_ker_le_iff {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    LinearMap.ker (θ r hr) ≤ LinearMap.ker (θ s hs) ↔ K (r-1) ≤ K (s-1) := by
  rw [← Submodule.map_le_map_iff_of_injective (thetaSource_injective p e J x y z v),
    thetaMap_ker_image, thetaMap_ker_image]
  rfl

theorem thetaMap_ker_lt_iff {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    LinearMap.ker (θ r hr) < LinearMap.ker (θ s hs) ↔ K (r-1) < K (s-1) := by
  rw [lt_iff_le_not_ge, thetaMap_ker_le_iff, thetaMap_ker_le_iff, lt_iff_le_not_ge]

theorem thetaMap_ker_eq_iff {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    LinearMap.ker (θ r hr) = LinearMap.ker (θ s hs) ↔ K (r-1) = K (s-1) := by
  rw [le_antisymm_iff, thetaMap_ker_le_iff, thetaMap_ker_le_iff, le_antisymm_iff]

variable [IsNoetherianRing R]

theorem thetaMap_stabilizes_iff {r : ℕ} (hr : 1 ≤ r) :
    (∀ s (hrs : r ≤ s), LinearMap.ker (θ r hr) = LinearMap.ker (θ s (hr.trans hrs))) ↔
      stableOffset p e J H + 1 ≤ r := by
  constructor
  · intro h
    have hi : stableOffset p e J H ≤ r-1 := by
      apply stableOffset_le
      intro j hj
      have hrs : r ≤ j+1 := by omega
      exact (thetaMap_ker_eq_iff p e J x y z v hr (hr.trans hrs)).mp (h (j+1) hrs)
    omega
  · intro hu s hrs
    apply (thetaMap_ker_eq_iff p e J x y z v hr (hr.trans hrs)).mpr
    have hm := thetaKernel_mono p e J H
    exact le_antisymm (hm (Nat.sub_le_sub_right hrs 1))
      ((stableOffset_spec p e J H (s-1)).trans (hm (show stableOffset p e J H ≤ r-1 by omega)))

/-- The least one-based stabilization index for the actual linear maps,
not just a bound on the time at which the chain becomes constant. -/
theorem thetaMap_isLeast :
    IsLeast {r : ℕ | ∃ hr : 1 ≤ r,
      ∀ s (hrs : r ≤ s), LinearMap.ker (θ r hr) = LinearMap.ker (θ s (hr.trans hrs))}
      (stableOffset p e J H + 1) := by
  refine ⟨⟨Nat.succ_pos _,(thetaMap_stabilizes_iff p e J x y z v _).mpr le_rfl⟩,?_⟩
  rintro r ⟨hr,h⟩
  exact (thetaMap_stabilizes_iff p e J x y z v hr).mp h

end FRegularity.PaperCompletion

#print axioms FRegularity.PaperCompletion.thetaMap_mk
#print axioms FRegularity.PaperCompletion.thetaSource_injective
#print axioms FRegularity.PaperCompletion.thetaMap_ker_image
#print axioms FRegularity.PaperCompletion.thetaMap_ker_lt_iff
#print axioms FRegularity.PaperCompletion.thetaMap_isLeast
