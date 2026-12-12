import EpiFrame
import EpiCompare

/-!
# Evaluating the two rational vectors in a p-adic direct sum
-/

noncomputable section
namespace OnePrime
open Finsupp

variable {p : ℕ} [Fact p.Prime] {V W : Type}

def weight (A : Frame V) : Vec V →+ Vec V where
  toFun x := onFinset x.support (fun i => A.colour i * x i) (fun i h =>
    mem_support_iff.mpr fun e => h (by simp [e]))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

@[simp] theorem weight_apply (A : Frame V) (x : Vec V) (i : V) :
    weight A x i = A.colour i * x i := rfl

theorem weight_single (A : Frame V) (i : V) (r : ℚ) :
    weight A (single i r) = single i (A.colour i * r) := by
  classical
  ext j
  by_cases h : i = j
  · subst j; simp
  · simp [single_eq_of_ne h]

theorem weight_natural {A : Frame V} {B : Frame W} {f : V → W} (h : Respects A B f)
    (x : Vec V) : weight B (mapDomain f x) = mapDomain f (weight A x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b l r => simp only [mapDomain_add,map_add,l,r]
  | single i c => rw [mapDomain_single,weight_single,weight_single,mapDomain_single,h.paint]

def scalar (p : ℕ) [Fact p.Prime] : Vec V →+ (V →₀ ℚ_[p]) :=
  mapRange.addMonoidHom (algebraMap ℚ ℚ_[p]).toAddMonoidHom

@[simp] theorem scalar_apply (x : Vec V) (i : V) :
    scalar p x i = (x i : ℚ_[p]) := rfl

theorem scalar_single (i : V) (r : ℚ) :
    scalar p (single i r) = single i (r : ℚ_[p]) := by
  classical
  ext j
  by_cases h : i = j
  · subst j; simp
  · simp [single_eq_of_ne h]

theorem scalar_natural (f : V → W) (x : Vec V) :
    scalar p (mapDomain f x) = mapDomain f (scalar p x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b l r => simp only [mapDomain_add,map_add,l,r]
  | single i c => rw [mapDomain_single,scalar_single,scalar_single,mapDomain_single]

def signal (u : Key p) (A : Frame V) : Pair V →+ (V →₀ ℚ_[p]) where
  toFun x := scalar p x.1 + u.t • scalar p x.2 + (u.t^3) • scalar p (weight A x.2) +
    (u.t^5) • scalar p (mapDomain A.parent x.2)
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,mapDomain_add,smul_add]; abel

theorem signal_at (u : Key p) (A : Frame V) (x : Pair V) (i : V) :
    signal u A x i =
      value u (x.1 i) (x.2 i) (A.colour i) (mapDomain A.parent x.2 i) := by
  simp [signal,value,mul_comm]

theorem signal_natural (u : Key p) {A : Frame V} {B : Frame W} {f : V → W}
    (h : Respects A B f) (x : Pair V) :
    signal u B (shove f x) = mapDomain f (signal u A x) := by
  simp only [signal,AddMonoidHom.coe_mk,ZeroHom.coe_mk,shove_l,shove_r,weight_natural h,
    parent_natural h,mapDomain_smul,mapDomain_add]
  simp only [scalar_natural,mapDomain_smul,mapDomain_add]

theorem signal_scale (u : Key p) (A : Frame V) (x : Pair V) (q : ℚ) (i : V) :
    signal u A (q • x) i = (q : ℚ_[p]) * signal u A x i := by
  rw [signal_at,signal_at]
  simp [value,mapDomain_smul]
  ring

theorem signal_base (u : Key p) (A : Frame V) (x : Vec V) :
    signal u A (x,0) = scalar p x := by simp [signal]

theorem signal_top (u : Key p) (A : Frame V) (i : V) :
    signal u A (0,single i 1) =
      single i u.t + single i ((A.colour i : ℚ_[p]) * u.t^3) +
      single (A.parent i) (u.t^5) := by
  simp [signal,weight_single,scalar_single,Finsupp.smul_single,mul_comm]

end OnePrime

#print axioms OnePrime.signal_at
#print axioms OnePrime.signal_natural
#print axioms OnePrime.signal_scale
#print axioms OnePrime.signal_top
