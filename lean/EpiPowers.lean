import EpiGroup

/-!
# Exact divisibility tests

The signal measures p-height. For every integer prime to p, only the
rational coefficient conditions matter. Every group homomorphism is a
contraction for the p-power filtrations.
-/

noncomputable section
namespace OnePrime
open Polynomial Finsupp

variable {p : ℕ} [hp : Fact p.Prime] {V W : Type}
variable {R : Budget p} {u : Key p} {A : Frame V} {B : Frame W}

theorem value_zero {a b c d : ℚ} (h : value u a b c d = 0) : a = 0 ∧ b = 0 := by
  have e : packet a b c d = 0 := u.separates (by rw [evaluate,h,map_zero])
  have ec (n : ℕ) := congrArg (fun z : ℚ[X] => coeff z n) e
  constructor
  · simpa [packet,coeff_mul_X_pow',coeff_C] using ec 0
  · simpa [packet,coeff_mul_X_pow',coeff_C] using ec 1

theorem phi_injective : Function.Injective (phi R u A) := by
  intro x y h
  have z : signal u A (x-y).val = 0 := show phi R u A (x-y) = 0 by rw [map_sub,h,sub_self]
  have e (i : V) : (x-y).val.1 i = 0 ∧ (x-y).val.2 i = 0 := by
    have hi := congrArg (fun f : V →₀ ℚ_[p] => f i) z
    simp only [signal_at,zero_apply] at hi
    exact value_zero hi
  apply sub_eq_zero.mp
  exact Subtype.ext (Prod.ext (Finsupp.ext fun i => (e i).1) (Finsupp.ext fun i => (e i).2))

theorem divide_iff {m : ℕ} (hm : m ≠ 0) (x : group R u A) :
    (∃ y : group R u A, m • y = x) ↔ (m:ℚ)⁻¹ • x.val ∈ group R u A := by
  have e : (m:ℚ) ≠ 0 := by exact_mod_cast hm
  constructor
  · rintro ⟨y,rfl⟩
    rw [AddSubgroup.coe_nsmul,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ e]
    exact y.property
  · intro hy
    refine ⟨⟨_,hy⟩,Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul,← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ e x.val

theorem p_power (x : group R u A) (n : ℕ) :
    (∃ y : group R u A, (p^n) • y = x) ↔ Small n (phi R u A x) := by
  constructor
  · rintro ⟨y,rfl⟩ i
    rw [map_nsmul,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_pow]
    exact tiny.times (by simp [tiny,norm_pow]) (Integral.atIndex (phi_int R u A y) i)
  · intro h
    rw [divide_iff (pow_ne_zero n hp.out.ne_zero),Nat.cast_pow]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      simpa only [Prod.smul_fst,Finsupp.smul_apply,smul_eq_mul,div_eq_inv_mul] using
        R.shrink_pow (x.property.1.1 i) n
    · intro i
      simpa only [Prod.smul_snd,Finsupp.smul_apply,smul_eq_mul,div_eq_inv_mul] using
        R.shrink_pow (x.property.1.2 i) n
    · intro i
      rw [signal_scale,Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast,← div_eq_inv_mul]
      simpa only [tiny,pow_zero] using rescale (h i)

theorem finite_height {x : group R u A} (hx : x ≠ 0) :
    ∃ n : ℕ, ¬ ∃ y : group R u A, (p^n) • y = x := by
  by_contra! h
  apply hx
  apply phi_injective
  rw [map_zero]
  ext i
  exact vanishes (fun n => (p_power x n).mp (h n) i)

theorem away {m : ℕ} (hm : ¬ p ∣ m) (x : group R u A) :
    (∃ y : group R u A, m • y = x) ↔ Safe R ((m:ℚ)⁻¹ • x.val) := by
  have nz : m ≠ 0 := by intro z; exact hm (by simp [z])
  rw [divide_iff nz]
  have unit : ‖(m:ℚ_[p])‖ = 1 := by
    refine le_antisymm (by simpa using padicNormE.norm_int_le_one (p:=p) (m:ℤ)) (le_of_not_gt ?_)
    intro a
    have d := (padicNormE.norm_int_lt_one_iff_dvd (p:=p) m).mp (by simpa using a)
    exact hm (by exact_mod_cast d)
  refine ⟨fun e => e.1,fun h => ⟨h,?_⟩⟩
  intro i
  unfold tiny
  rw [signal_scale,Rat.cast_inv,Rat.cast_natCast,norm_mul,norm_inv,unit,inv_one,one_mul]
  exact x.property.2 i

theorem contract (h : group R u A →+ group R u B) {x : group R u A} {n : ℕ}
    (a : Small n (phi R u A x)) : Small n (phi R u B (h x)) := by
  obtain ⟨y,rfl⟩ := (p_power x n).mpr a
  rw [map_nsmul]
  exact (p_power _ _).mp ⟨h y,rfl⟩

end OnePrime

#print axioms OnePrime.phi_injective
#print axioms OnePrime.p_power
#print axioms OnePrime.finite_height
#print axioms OnePrime.away
#print axioms OnePrime.contract
