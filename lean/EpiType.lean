import EpiProfile

/-!
# All nonzero elements have the prescribed type

Agreement at every infinite entry and outside a finite initial interval
is the usual equivalence of height sequences.
-/

noncomputable section
namespace OnePrime
open Finsupp

def HasType {L : Type} [AddCommGroup L] (τ : Profile) (x : L) : Prop :=
  (∀ q : ℕ, q.Prime → ((∀ n : ℕ, ∃ y, (q^n) • y = x) ↔ τ q = none)) ∧
  ∃ N : ℕ, ∀ q : ℕ, q.Prime → N < q → ∀ n : ℕ, (∃ y, (q^n) • y = x) ↔
    ∀ k, τ q = some k → n ≤ k

variable {V : Type} {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {τ : Profile} {u : Key p} {A : Frame V}

def fitsEntry (τ : Profile) (q : ℕ) [Fact q.Prime] (n : ℕ) (v : Vec V) :=
  ∀ i, ∀ k, τ q = some k → tiny n ((q:ℚ_[q])^k * (v i:ℚ_[q]))

theorem away_test (x : group (prescribed τ p) u A) (ne : q ≠ p) (n : ℕ) :
    (∃ y, (q^n) • y = x) ↔ fitsEntry τ q n x.val.1 ∧ fitsEntry τ q n x.val.2 := by
  have nd : ¬ p ∣ q^n := fun d => ne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp
    (hp.out.dvd_of_dvd_pow d)).symm
  rw [away nd]
  exact and_congr (forall_congr' fun i => entry (x.property.1.1 i) ne n)
    (forall_congr' fun i => entry (x.property.1.2 i) ne n)

theorem all_levels {v : Vec V} {k : ℕ} (e : τ q = some k) (h : ∀ n, fitsEntry τ q n v) :
    v = 0 := by
  ext i
  have a := vanishes (fun n => h n i k e)
  have z := (mul_eq_zero.mp a).resolve_left (pow_ne_zero k (prime_ne q))
  exact_mod_cast z

def heightBound (v : Vec V) : ℕ := v.support.sup fun i => (v i).num.natAbs + (v i).den

theorem usable_vector {v : Vec V} (h : heightBound v < q) (i : V) :
    usable (v i) q := by
  intro ne
  have b : (v i).num.natAbs + (v i).den ≤ heightBound v :=
    Finset.le_sup (f := fun j => (v j).num.natAbs + (v j).den) (mem_support_iff.mpr ne)
  exact eventually_usable (v i) (lt_of_le_of_lt b h) ne

theorem homogeneous (hpfin : τ p ≠ none) (x : group (prescribed τ p) u A)
    (hx : x ≠ 0) : HasType τ x := by
  constructor
  · intro q hq'
    letI : Fact q.Prime := ⟨hq'⟩
    by_cases e : q = p
    · subst q
      obtain ⟨n,h⟩ := finite_height hx
      exact iff_of_false (fun z => h (z n)) hpfin
    simp_rw [away_test x e]
    constructor
    · intro h
      cases a : τ q with
      | none => rfl
      | some k =>
        apply (hx _).elim
        apply Subtype.ext
        exact Prod.ext (all_levels a (fun n => (h n).1)) (all_levels a (fun n => (h n).2))
    · intro z n
      constructor <;> intro i k hk <;> rw [z] at hk <;> contradiction
  · refine ⟨p + heightBound x.val.1 + heightBound x.val.2,?_⟩
    intro q hq' big n
    letI : Fact q.Prime := ⟨hq'⟩
    have a : heightBound x.val.1 < q := by omega
    have b : heightBound x.val.2 < q := by omega
    rw [away_test x (show q ≠ p by omega)]
    constructor
    · rintro ⟨l,r⟩ k hk
      by_contra fail
      apply hx
      apply Subtype.ext
      exact Prod.ext (Finsupp.ext fun i =>
        ((usable_test (usable_vector a i)).mp (l i k hk)).resolve_right fail)
        (Finsupp.ext fun i => ((usable_test (usable_vector b i)).mp (r i k hk)).resolve_right fail)
    · intro h
      exact ⟨fun i k hk => (usable_test (usable_vector a i)).mpr (Or.inr (h k hk)),
        fun i k hk => (usable_test (usable_vector b i)).mpr (Or.inr (h k hk))⟩

end OnePrime

#print axioms OnePrime.away_test
#print axioms OnePrime.homogeneous
