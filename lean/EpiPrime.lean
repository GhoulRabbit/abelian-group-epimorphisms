import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# One integral scalar and a coefficient test

The odd powers 1, 3 and 5 record three coordinates at once. Comparison in
degree 2 will ensure that additive maps preserve the constant coordinates.
-/

noncomputable section
namespace OnePrime
open Polynomial

variable {p : ℕ} [Fact p.Prime]

structure Key (p : ℕ) [Fact p.Prime] where
  t : ℚ_[p]
  unitBall : ‖t‖ ≤ 1
  separates : Function.Injective (aeval t : ℚ[X] →ₐ[ℚ] ℚ_[p])

theorem key_exists (p : ℕ) [Fact p.Prime] : Nonempty (Key p) := by
  classical
  letI : Countable ℚ[X] := Cardinal.mk_le_aleph0_iff.mp
    (le_trans Polynomial.cardinalMk_le_max (max_le Cardinal.mk_le_aleph0 le_rfl))
  let P := {u : ℚ[X] // u ≠ 0}
  let root (u : P) := {x : ℚ_[p] | (u.val.map (algebraMap ℚ ℚ_[p])).IsRoot x}
  have fin (u : P) : (root u).Finite :=
    finite_setOf_isRoot ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[p]).injective).mpr u.property)
  have d (u : P) : Dense (root u)ᶜ := by
    apply dense_iff_inter_open.mpr
    intro U ho hU
    obtain ⟨x,hx⟩ := hU
    have inf := infinite_of_mem_nhds x (ho.mem_nhds hx)
    by_contra! t
    apply inf
    apply (fin u).subset
    intro y hy
    by_contra absent
    exact Set.nonempty_iff_ne_empty.mp (show (U ∩ (root u)ᶜ).Nonempty from ⟨y,hy,absent⟩) t
  have den : Dense (⋂ u, (root u)ᶜ) :=
    dense_iInter_of_isOpen (fun u => (fin u).isClosed.isOpen_compl) d
  obtain ⟨x,hx,hr⟩ := den.inter_open_nonempty (Metric.ball 0 1) Metric.isOpen_ball
    ⟨0,Metric.mem_ball_self zero_lt_one⟩
  refine ⟨x,le_of_lt (by simpa [Metric.mem_ball] using hx),?_⟩
  apply transcendental_iff_injective.mp
  apply transcendental_iff.mpr
  intro u hu
  exact Classical.byContradiction fun nz => (Set.mem_iInter.mp hr ⟨u,nz⟩) (by
    change eval x (u.map (algebraMap ℚ ℚ_[p])) = 0
    rw [eval_map,← aeval_def]
    exact hu)

/-- An additive coefficient group containing the integers and closed
under division by p. No closure under products is needed. -/
structure Budget (p : ℕ) where
  allowed : AddSubgroup ℚ
  one : 1 ∈ allowed
  shrink : ∀ x ∈ allowed, x / p ∈ allowed

omit [Fact p.Prime] in
theorem Budget.integer (R : Budget p) (i : ℤ) : (i : ℚ) ∈ R.allowed := by
  simpa using R.allowed.zsmul_mem R.one i

omit [Fact p.Prime] in
theorem Budget.shrink_pow (R : Budget p) {x : ℚ} (hx : x ∈ R.allowed) (n : ℕ) :
    x / (p:ℚ)^n ∈ R.allowed := by
  induction n with
  | zero => simpa using hx
  | succ n h => rw [pow_succ,← div_div]
                exact R.shrink _ h

abbrev tiny (n : ℕ) (x : ℚ_[p]) := ‖x‖ ≤ ‖(p : ℚ_[p])‖ ^ n

theorem tiny.add {n : ℕ} {x y : ℚ_[p]} (a : tiny n x) (b : tiny n y) : tiny n (x+y) :=
  le_trans (padicNormE.nonarchimedean ..) (max_le a b)

theorem tiny.neg {n : ℕ} {x : ℚ_[p]} (a : tiny n x) : tiny n (-x) := by
  simpa [tiny] using a

theorem tiny.sub {n : ℕ} {x y : ℚ_[p]} (a : tiny n x) (b : tiny n y) : tiny n (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem tiny.times {n : ℕ} {x y : ℚ_[p]} (a : tiny n x) (b : ‖y‖ ≤ 1) :
    tiny n (x*y) := by
  unfold tiny
  rw [norm_mul]
  exact le_trans (mul_le_of_le_one_right (norm_nonneg _) b) a

theorem vanishes {x : ℚ_[p]} (h : ∀ n, tiny n x) : x = 0 := by
  by_contra ne
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ne)
    (padicNormE.norm_p_lt_one (p := p))
  exact (not_lt.mpr (h n)) hn

theorem approx {x : ℚ_[p]} (h : ‖x‖ ≤ 1) (n : ℕ) :
    ∃ a : ℕ, tiny n (x - (a : ℚ_[p])) := by
  let u : ℤ_[p] := ⟨x,h⟩
  refine ⟨u.appr n,?_⟩
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n u)
  have eq := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hy
  have eq' : x - ↑(u.appr n) = (p : ℚ_[p])^n * (y : ℚ_[p]) := by
    simpa [u] using eq
  rw [eq']
  exact tiny.times (by simp [tiny,norm_pow]) y.property


theorem prime_ne (p : ℕ) [hp : Fact p.Prime] : (p : ℚ_[p]) ≠ 0 := by
  exact_mod_cast hp.out.ne_zero

theorem rescale {x : ℚ_[p]} {n : ℕ} (h : tiny n x) :
    ‖x / (p:ℚ_[p])^n‖ ≤ 1 := by
  rw [norm_div,norm_pow,div_le_one (pow_pos (norm_pos_iff.mpr (prime_ne p)) n)]
  exact h

theorem approximate_any (R : Budget p) (x : ℚ_[p]) :
    ∃ q ∈ R.allowed, ‖x - (q : ℚ_[p])‖ ≤ 1 := by
  by_cases z : x = 0
  · exact ⟨0,R.allowed.zero_mem,by simp [z]⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr z))
    (padicNormE.norm_p_lt_one (p := p))
  have small : ‖x * (p:ℚ_[p])^n‖ ≤ 1 := by
    rw [norm_mul,norm_pow,mul_comm]
    rw [← le_div_iff₀ (norm_pos_iff.mpr z),one_div]
    exact hn.le
  obtain ⟨a,h⟩ := approx small n
  have ha : (a:ℚ) ∈ R.allowed := by simpa using R.integer a
  refine ⟨(a:ℚ) / (p:ℚ)^n,R.shrink_pow ha n,?_⟩
  have d := rescale h
  rw [sub_div,mul_div_cancel_right₀ _ (pow_ne_zero n (prime_ne p))] at d
  push_cast
  exact d

end OnePrime

#print axioms OnePrime.key_exists
#print axioms OnePrime.vanishes
#print axioms OnePrime.approx
#print axioms OnePrime.approximate_any
