module

public import FRegularity.Affine.WeakFLocusVertex1ad3
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Hochster, Epilogue, Question 6 in prime characteristic

Over every perfect field of characteristic p there is an affine domain
whose weakly F-regular locus fails to be open both in the prime spectrum
and on the space of closed points.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.WeakLocus
open PrimeSpectrum

variable (k : Type) [Field k]

local notation "A" => Polynomial k
local notation "t" => (Polynomial.X : A)
local notation "C" => (interpolationAlgebra t)

/-- The point t = 0 on the parameter line. -/
@[expose] noncomputable def zeroIdeal : Ideal A := Ideal.span {t}

instance zeroMax : (zeroIdeal k).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X

/-- The point over 0 in the section of vertices. -/
@[expose] noncomputable def origin : PrimeSpectrum C :=
  ⟨(zeroIdeal k).comap (coeff t), inferInstance⟩

theorem originClosed : IsClosed {origin k} :=
  (isClosed_singleton_iff_isMaximal _).mpr (Ideal.comap_isMaximal_of_surjective (coeff t)
    (fun a ↦ ⟨algebraMap A C a, coeff_base t a⟩))

theorem line_le_origin : line t ≤ origin k :=
  fun _ h ↦ Ideal.mem_comap.mpr ((RingHom.mem_ker.mp h).symm ▸ (zeroIdeal k).zero_mem)

theorem parameter_origin : algebraMap A C t ∈ (origin k).asIdeal :=
  Ideal.mem_comap.mpr ((coeff_base t t).symm ▸
    (show t ∈ zeroIdeal k from Ideal.subset_span (Set.mem_singleton t)))

theorem specialized : line t < origin k :=
  lt_of_le_not_ge (line_le_origin k)
    (fun h ↦ parameter_out Polynomial.X_ne_zero (h (parameter_origin k)))

local notation "D" => Localization.AtPrime (zeroIdeal k)
local notation "ι" => (algebraMap A D)

theorem inject : Function.Injective ι :=
  IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors (zeroIdeal k))

theorem parameter_mem : ι t ∈ IsLocalRing.maximalIdeal D :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff D (zeroIdeal k) t).mpr
    (Ideal.subset_span (Set.mem_singleton t))

theorem origin_eq :
    origin k = (⟨(interpolationVertex (ι t)).comap (interpolationBaseChange ι t),
      inferInstance⟩ : PrimeSpectrum C) :=
  PrimeSpectrum.ext (Ideal.ext fun g ↦
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff D (zeroIdeal k) (coeff t g)).symm.trans
      (show ι (coeff t g) ∈ IsLocalRing.maximalIdeal D ↔
        MvPolynomial.constantCoeff (MvPolynomial.map ι g.val) ∈ IsLocalRing.maximalIdeal D from
        iff_of_eq (congrArg (· ∈ IsLocalRing.maximalIdeal D)
          (MvPolynomial.constantCoeff_map ι g.val).symm))))

theorem origin_of_parameter {Q : PrimeSpectrum C} (hP : line t ≤ Q)
    (ht : algebraMap A C t ∈ Q.asIdeal) : origin k = Q :=
  let f := algebraMap A C
  have hm := (isClosed_singleton_iff_isMaximal (origin k)).mp (originClosed k)
  PrimeSpectrum.ext (hm.eq_of_le Q.isPrime.ne_top fun g hg ↦
    have hs : g - f (coeff t g) ∈ (line t).asIdeal := RingHom.mem_ker.mpr
      ((map_sub (coeff t) _ _).trans (sub_eq_zero.mpr (coeff_base t _).symm))
    have he : coeff t g ∈ Ideal.span ({t} : Set A) := hg
    let ⟨a, ha⟩ := Ideal.mem_span_singleton.mp he
    have hi : f (coeff t g) ∈ Q.asIdeal :=
      ((congrArg f ha).trans (map_mul f t a)).symm ▸
        Q.asIdeal.mul_mem_right (f a) ht
    (sub_add_cancel g (f (coeff t g))) ▸ Q.asIdeal.add_mem (hP hs) hi)

variable (p : ℕ) [Fact p.Prime] [CharP k p]

local instance familyChar : ExpChar C p :=
  (interpolationAlgebra t).val.toRingHom.expChar Subtype.val_injective p

/-- The whole punctured line consists of bad points, for every field. -/
theorem puncturedLine (Q : PrimeSpectrum C)
    (hQ : line t ≤ Q) (htQ : algebraMap A C t ∉ Q.asIdeal) : Q ∉ locus p C :=
  letI : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (zeroIdeal k).primeCompl D inferInstance
  punctured Polynomial.X_ne_zero ι (inject k) (parameter_mem k) Q hQ htQ

variable [PerfectRing k p]

/-- The stalk of the *affine* family at the origin is weakly F-regular. -/
theorem origin_mem : origin k ∈ locus p C :=
  letI : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (zeroIdeal k).primeCompl D inferInstance
  letI : ExpChar D p := expChar_of_injective_algebraMap (inject k) p
  let E := vertexEquiv (zeroIdeal k).primeCompl t (inject k)
  let Q : PrimeSpectrum C :=
    ⟨(interpolationVertex (ι t)).comap (interpolationBaseChange ι t), inferInstance⟩
  letI : ExpChar (Localization.AtPrime Q.asIdeal) p :=
    expChar_of_injective_algebraMap (R := ↥C) («A» := Localization.AtPrime Q.asIdeal)
      (IsLocalization.injective (Localization.AtPrime Q.asIdeal)
      (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)) p
  have hQ : Q ∈ locus p C := ofEquiv (p := p) E
    (vertexWeak (p := p) (zeroIdeal k).primeCompl (parameter_mem k)
      ((map_ne_zero_iff ι (inject k)).mpr Polynomial.X_ne_zero))
  (origin_eq k).symm ▸ hQ

/-- On the section of vertices the origin is the unique weakly F-regular point. -/
theorem onLine (Q : PrimeSpectrum C) (hQ : line t ≤ Q) :
    Q ∈ locus p C ↔ Q = origin k :=
  ⟨fun h ↦ (origin_of_parameter k hQ
    (by_contradiction fun ht ↦ puncturedLine k p Q hQ ht h)).symm,
   fun h ↦ h.symm ▸ origin_mem k p⟩

/-- In particular the generic point specializes to a good closed point. -/
theorem nonopen :
    ¬ IsOpen (locus p C) ∧ ¬ IsOpen (closedLocus p C) :=
  letI : Algebra.FiniteType k C :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) (globalFiniteType k p)
  letI : IsJacobsonRing C := isJacobsonRing_of_finiteType («A» := k)
  bothNotOpen (line_le_origin k) (originClosed k) (parameter_out Polynomial.X_ne_zero)
    (origin_mem k p) (puncturedLine k p)

/-- The affine counterexample includes the prime chain, both membership
tests and both non-openness conclusions. -/
@[expose] def AffineFailure (K : Type) [Field K] (r : ℕ) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : IsDomain B)
    (_ : IsNoetherianRing B) (_ : ExpChar B r),
    CharP B r ∧ Algebra.FiniteType K B ∧ (frobenius B r).Finite ∧
    (∃ P m : PrimeSpectrum B, P < m ∧ IsClosed {m} ∧
      m ∈ locus r B ∧ P ∉ locus r B ∧
      ∀ Q : PrimeSpectrum B, P ≤ Q → (Q ∈ locus r B ↔ Q = m)) ∧
    ¬ IsOpen (locus r B) ∧ ¬ IsOpen (closedLocus r B)

theorem affineCounterexample : AffineFailure k p :=
  letI hft : Algebra.FiniteType k C :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) (globalFiniteType k p)
  ⟨C, inferInstance, inferInstance, inferInstance, Algebra.FiniteType.isNoetherianRing k C,
    familyChar k p, (expChar_prime_iff C (Fact.out : p.Prime)).mp inferInstance, hft,
    finite_frobenius_of_finiteType (finitePerfectFrobenius (k := k)),
    ⟨line t, origin k, specialized k, originClosed k, origin_mem k p,
      puncturedLine k p _ le_rfl (parameter_out Polynomial.X_ne_zero), onLine k p⟩,
    nonopen k p⟩

omit [PerfectRing k p] in
/-- The case explicitly singled out in the question. -/
theorem algebraicallyClosedCounterexample [IsAlgClosed k] : AffineFailure k p :=
  letI : PerfectRing k p := PerfectField.toPerfectRing p
  affineCounterexample k p

end FRegularity.WeakLocus
