import EpiSignal

/-!
# The group of integral signals with prescribed rational coefficients
-/

noncomputable section
namespace OnePrime
open Finsupp

variable {p : ℕ} [Fact p.Prime] {V W : Type}

def Small (n : ℕ) (z : V →₀ ℚ_[p]) := ∀ i, tiny n (z i)
abbrev Integral (z : V →₀ ℚ_[p]) := Small 0 z

theorem Integral.atIndex {z : V →₀ ℚ_[p]} (h : Integral z) (i : V) : ‖z i‖ ≤ 1 := by
  simpa only [tiny,pow_zero] using h i

theorem Small.zero (n : ℕ) : Small n (0 : V →₀ ℚ_[p]) := by
  intro i
  simp only [tiny,zero_apply,norm_zero]
  exact pow_nonneg (norm_nonneg _) _

theorem Small.add {n : ℕ} {x y : V →₀ ℚ_[p]} (a : Small n x) (b : Small n y) :
    Small n (x+y) := fun i => (a i).add (b i)

theorem Small.sub {n : ℕ} {x y : V →₀ ℚ_[p]} (a : Small n x) (b : Small n y) :
    Small n (x-y) := fun i => (a i).sub (b i)

theorem Small.singleton {n : ℕ} {a : ℚ_[p]} (i : V) (h : tiny n a) :
    Small n (single i a) := by
  intro j
  by_cases e : i = j
  · subst j; rwa [single_eq_same]
  · rw [single_eq_of_ne e]
    exact Small.zero (V := V) n j

theorem Small.push {n : ℕ} {z : V →₀ ℚ_[p]} (h : Small n z) (f : V → W) :
    Small n (mapDomain f z) :=
  push_mem (P := tiny n) (by simp only [tiny,norm_zero]; exact pow_nonneg (norm_nonneg _) _)
    (fun _ _ => tiny.add) f z h

def Safe (R : Budget p) (x : Pair V) :=
  (∀ i, x.1 i ∈ R.allowed) ∧ (∀ i, x.2 i ∈ R.allowed)

omit [Fact p.Prime] in
theorem Safe.push {R : Budget p} {x : Pair V} (h : Safe R x) (f : V → W) : Safe R (shove f x) :=
  ⟨push_mem (P := (· ∈ R.allowed)) R.allowed.zero_mem (fun _ _ => R.allowed.add_mem) f _ h.1,
   push_mem (P := (· ∈ R.allowed)) R.allowed.zero_mem (fun _ _ => R.allowed.add_mem) f _ h.2⟩

def group (R : Budget p) (u : Key p) (A : Frame V) : AddSubgroup (Pair V) where
  carrier := {x | Safe R x ∧ Integral (signal u A x)}
  zero_mem' := by
    refine ⟨⟨fun _ => R.allowed.zero_mem,fun _ => R.allowed.zero_mem⟩,?_⟩
    rw [map_zero]
    exact Small.zero _
  add_mem' := by
    intro a b ha hb
    refine ⟨⟨fun i => R.allowed.add_mem (ha.1.1 i) (hb.1.1 i),
      fun i => R.allowed.add_mem (ha.1.2 i) (hb.1.2 i)⟩,?_⟩
    rw [map_add]
    exact Small.add ha.2 hb.2
  neg_mem' := by
    intro a ha
    refine ⟨⟨fun i => R.allowed.neg_mem (ha.1.1 i),
      fun i => R.allowed.neg_mem (ha.1.2 i)⟩,?_⟩
    rw [map_neg]
    exact fun i => (ha.2 i).neg

variable (R : Budget p) (u : Key p) (A : Frame V)

omit [Fact p.Prime] in
theorem single_ok (i j : V) : (single i (1:ℚ)) j ∈ R.allowed := by
  by_cases e : i = j
  · subst j; rw [single_eq_same]; exact R.one
  · rw [single_eq_of_ne e]; exact R.allowed.zero_mem

def base (i : V) : group R u A := by
  refine ⟨(single i 1,0),⟨single_ok R i,fun _ => R.allowed.zero_mem⟩,?_⟩
  rw [signal_base,scalar_single]
  exact Small.singleton i (by simp [tiny])

def mark (i : V) : group R u A := by
  refine ⟨(0,single i 1),⟨fun _ => R.allowed.zero_mem,single_ok R i⟩,?_⟩
  rw [signal_top]
  have hu (k : ℕ) : ‖u.t^k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) u.unitBall
  have hc : ‖(A.colour i : ℚ_[p])‖ ≤ 1 := by
    simpa using padicNormE.norm_int_le_one (p := p) (A.colour i : ℤ)
  refine Small.add (Small.add (Small.singleton i ?_) (Small.singleton i ?_))
    (Small.singleton _ ?_)
  · simpa only [tiny,pow_zero] using u.unitBall
  · simpa only [tiny,pow_zero,norm_mul] using
      mul_le_one₀ hc (norm_nonneg _) (hu 3)
  · simpa only [tiny,pow_zero] using hu 5

def phi : group R u A →+ (V →₀ ℚ_[p]) :=
  (signal u A).comp (group R u A).subtype

theorem phi_int (x : group R u A) : Integral (phi R u A x) := x.property.2

theorem phi_base (i : V) : phi R u A (base R u A i) = single i 1 := by
  change signal u A (single i 1,0) = _
  rw [signal_base,scalar_single,Rat.cast_one]

def slope (i : V) : ℚ_[p] := u.t + (A.colour i : ℚ_[p]) * u.t^3

theorem phi_mark (i : V) : phi R u A (mark R u A i) =
    single i (slope u A i) + single (A.parent i) (u.t^5) := by
  change signal u A (0,single i 1) = _
  rw [signal_top,slope,single_add]

end OnePrime

#print axioms OnePrime.phi_int
#print axioms OnePrime.phi_base
#print axioms OnePrime.phi_mark
