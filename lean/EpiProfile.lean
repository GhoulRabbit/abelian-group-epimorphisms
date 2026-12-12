import EpiPowers

/-!
# Prescribing all heights away from the coding prime

A finite entry k is recorded by some k and infinite height by none.
Only prime indices of a profile are used.
-/

noncomputable section
namespace OnePrime
open Finsupp

abbrev Profile := ℕ → Option ℕ

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem other_norm (ne : q ≠ p) : ‖(q:ℚ_[p])‖ = 1 := by
  refine le_antisymm (by simpa using padicNormE.norm_int_le_one (p:=p) (q:ℤ)) (le_of_not_gt ?_)
  intro a
  have d := (padicNormE.norm_int_lt_one_iff_dvd (p:=p) q).mp (by simpa using a)
  exact ne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp (by exact_mod_cast d)).symm

def bound (q : ℕ) [Fact q.Prime] (k : ℕ) (c : ℚ) :=
  ‖(q:ℚ_[q])^k * (c:ℚ_[q])‖ ≤ 1

theorem bound_other {k : ℕ} {c : ℚ} (a : bound q k c) (ne : p ≠ q) (n : ℕ) :
    bound q k ((p:ℚ)⁻¹ ^ n * c) := by
  unfold bound
  rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_inv,Rat.cast_natCast,mul_left_comm,
      norm_mul,norm_pow,norm_inv,other_norm ne,inv_one,one_pow,one_mul]
  exact a

def prescribed (τ : Profile) (p : ℕ) [hp : Fact p.Prime] : Budget p where
  allowed := {
    carrier := {c | ∀ q : ℕ, ∀ hq : Fact q.Prime, q ≠ p → ∀ k, τ q = some k → bound q k c}
    zero_mem' := by intros q hq _ k _; simp [bound]
    add_mem' := by
      intro c d hc hd q hq ne k e
      rw [bound,Rat.cast_add,mul_add]
      exact le_trans (padicNormE.nonarchimedean ..) (max_le (hc q hq ne k e) (hd q hq ne k e))
    neg_mem' := by
      intro c hc q hq ne k e
      rw [bound,Rat.cast_neg,mul_neg,norm_neg]
      exact hc q hq ne k e
  }
  one := by
    intro q hq _ k _
    rw [bound,Rat.cast_one,mul_one,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (padicNormE.norm_p_lt_one.le)
  shrink := by
    intro c hc q hq ne k e
    rw [div_eq_inv_mul]
    simpa only [pow_one] using bound_other (hc q hq ne k e) ne.symm 1

theorem bound_scale (n k : ℕ) (c : ℚ) :
    bound q k (((q^n:ℕ):ℚ)⁻¹ * c) ↔ tiny n ((q:ℚ_[q])^k * (c:ℚ_[q])) := by
  unfold bound tiny
  rw [Nat.cast_pow,Rat.cast_mul,Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast,
    mul_left_comm,← div_eq_inv_mul,norm_div,norm_pow (q:ℚ_[q]) n,
    div_le_one (pow_pos (norm_pos_iff.mpr (prime_ne q)) n)]

theorem entry {τ : Profile} {c : ℚ} (hc : c ∈ (prescribed τ p).allowed)
    (ne : q ≠ p) (n : ℕ) : (((q^n:ℕ):ℚ)⁻¹ * c) ∈ (prescribed τ p).allowed ↔
      ∀ k, τ q = some k → tiny n ((q:ℚ_[q])^k * (c:ℚ_[q])) := by
  constructor
  · intro h k e
    exact (bound_scale n k c).mp (h q hq ne k e)
  · intro h m hm ne' k e
    by_cases same : q = m
    · subst m
      exact (bound_scale n k c).mpr (h k e)
    · rw [Nat.cast_pow,← inv_pow]
      exact bound_other (hc m hm ne' k e) same n

def usable (c : ℚ) (q : ℕ) [Fact q.Prime] := c ≠ 0 → ‖(c:ℚ_[q])‖ = 1

theorem eventually_usable (c : ℚ) (big : c.num.natAbs + c.den < q) : usable c q := by
  intro nz
  have a : ¬ (q:ℤ) ∣ c.num := by
    rw [Int.natCast_dvd]
    intro d
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr nz)) d
    omega
  have b : ¬ (q:ℤ) ∣ (c.den:ℤ) := by
    rw [Int.natCast_dvd,Int.natAbs_natCast]
    intro d
    have h := Nat.le_of_dvd c.den_pos d
    omega
  have e (z : ℤ) (h : ¬ (q:ℤ) ∣ z) : ‖(z:ℚ_[q])‖ = 1 := by
    apply le_antisymm (padicNormE.norm_int_le_one _)
    exact le_of_not_gt (mt (padicNormE.norm_int_lt_one_iff_dvd z).mp h)
  have d : ‖(c.den:ℚ_[q])‖ = 1 := by simpa using e _ b
  rw [← Rat.num_div_den c,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,norm_div,
    e _ a,d,div_one]

theorem usable_test {k n : ℕ} {c : ℚ} (u : usable c q) :
    tiny n ((q:ℚ_[q])^k * (c:ℚ_[q])) ↔ (c = 0 ∨ n ≤ k) := by
  by_cases z : c = 0
  · simp only [z,Rat.cast_zero,mul_zero,or_true,true_or,tiny,norm_zero,iff_true]
    exact pow_nonneg (norm_nonneg _) _
  · unfold tiny
    rw [norm_mul,norm_pow,u z,mul_one,or_iff_right z,← not_lt,
       pow_lt_pow_iff_right_of_lt_one₀ (norm_pos_iff.mpr (prime_ne q)) padicNormE.norm_p_lt_one,
       not_lt]

end OnePrime

#print axioms OnePrime.bound_scale
#print axioms OnePrime.entry
#print axioms OnePrime.eventually_usable
#print axioms OnePrime.usable_test
