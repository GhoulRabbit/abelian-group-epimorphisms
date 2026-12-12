import EpiPartners
import EpiGroup

/-!
# Intertwining the two operators on all differences

On a free chain the last parent is zero. The universal object uses just
these chains and is independent of the two relations and the embedding.
-/

noncomputable section
namespace OnePrime
open Finsupp

def lineColour (d : Places) : ℕ := d.1.getD d.2.1 0 + 1

def lines : Frame Places := ⟨lineColour,id⟩

def stepAt : Places → ℚ →+ Vec Places
  | (t,a,r+1,k) => singleAddHom (t,a+1,r,k)
  | (_,_,0,_) => 0

def step : Vec Places →+ Vec Places := liftAddHom stepAt

theorem step_single (t : List ℕ) (a r k : ℕ) (x : ℚ) :
    step (single (t,a,r+1,k) x) = single (t,a+1,r,k) x := by
  rw [step,liftAddHom_apply_single]; rfl

theorem step_bottom (t : List ℕ) (a k : ℕ) (x : ℚ) : step (single (t,a,0,k) x) = 0 := by
  rw [step,liftAddHom_apply_single]; rfl

variable {G H : Reln} {f : ℕ → ℕ}

theorem colours (h : Embeds G H f) (d : Places) :
    (diagram G).colour ((pairs H f h.inj).left d) = lineColour d ∧
    (diagram G).colour ((pairs H f h.inj).right d) = lineColour d := by
  have l : colour G ((pairs H f h.inj).left d) = lineColour d :=
    paint_left H f G d.1 d.2.1 d.2.2.1 d.2.2.2
  refine ⟨l,?_⟩
  change colour G _ = _
  rw [← extend_colour h,(pairs H f h.inj).same,extend_colour h,l]

theorem weigh_diff (h : Embeds G H f) (x : Vec Places) :
    weight (diagram G) ((pairs H f h.inj).diff x) =
      (pairs H f h.inj).diff (weight lines x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
  | single d x =>
    rw [Differences.basis_vector,map_sub,weight_single,weight_single,weight_single,
      Differences.basis_vector,(colours h d).1,(colours h d).2]
    rfl

theorem parent_diff (H : Reln) (inj : Function.Injective f) (x : Vec Places) :
    push parent ((pairs H f inj).diff x) = (pairs H f inj).diff (step x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
  | single d x =>
    rw [Differences.basis_vector,map_sub,push_apply,push_apply,mapDomain_single,mapDomain_single]
    rcases d with ⟨t,a,(_|r),k⟩
    · rw [step_bottom,map_zero]
      change single (parent (leftAt H f t a 0 k)) x - single (parent (rightAt H f t a 0 k)) x = 0
      rw [end_pair,sub_self]
    · rw [step_single,Differences.basis_vector]
      change single (parent (leftAt H f t a (r+1) k)) x -
        single (parent (rightAt H f t a (r+1) k)) x = _
      rw [shift_left,shift_right]
      rfl

variable {p : ℕ} [Fact p.Prime]

def chainSignal (u : Key p) : Pair Places →+ (Places →₀ ℚ_[p]) where
  toFun x := scalar p x.1 + u.t • scalar p x.2 + (u.t^3) • scalar p (weight lines x.2) +
    (u.t^5) • scalar p (step x.2)
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]; abel

namespace Differences
variable {V W D : Type} {g : V → W} (S : Differences g D)

def both : Pair D →+ Pair V :=
  (S.diff.comp (AddMonoidHom.fst _ _)).prod (S.diff.comp (AddMonoidHom.snd _ _))

theorem scalar_diff (x : Vec D) : scalar p (S.diff x) = S.diff (scalar p x) := by
  rw [apply_diff,apply_diff,map_sub,scalar_natural,scalar_natural]

theorem smul_diff (t : ℚ_[p]) (x : D →₀ ℚ_[p]) : S.diff (t • x) = t • S.diff x := by
  rw [apply_diff,apply_diff,mapDomain_smul,mapDomain_smul,smul_sub]

end Differences

theorem signal_diff (u : Key p) (h : Embeds G H f) (x : Pair Places) :
    signal u (diagram G) ((pairs H f h.inj).both x) =
      (pairs H f h.inj).diff (chainSignal u x) := by
  let S := pairs H f h.inj
  change scalar p (S.diff x.1) + u.t • scalar p (S.diff x.2) +
    u.t^3 • scalar p (weight (diagram G) (S.diff x.2)) +
    u.t^5 • scalar p (push parent (S.diff x.2)) = _
  dsimp only [S]
  rw [weigh_diff h,parent_diff]
  simp only [chainSignal,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Differences.scalar_diff,
    map_add,Differences.smul_diff]

end OnePrime

#print axioms OnePrime.weigh_diff
#print axioms OnePrime.parent_diff
#print axioms OnePrime.signal_diff
