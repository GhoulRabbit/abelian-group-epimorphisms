import EpiPlaces
import EpiBasis

/-!
# Pair each surviving vertex with the matching ancestor of a representative
-/

noncomputable section
namespace OnePrime
open scoped Classical

variable (H : Reln) (f : ℕ → ℕ)

theorem extend_depth (w : Node) : depth (extend H f w) = depth w := by
  rcases w with xs|⟨t,a,r,k⟩
  · simp [extend,depth,realNode]
  · rw [extend]
    split
    next fit =>
      rw [climb,fit.1]
      change _ = r+1
      omega
    · rfl

theorem extend_climb (w : Node) (a : ℕ) :
    extend H f (parent^[a] w) = parent^[a] (extend H f w) := by
  induction a with
  | zero => rfl
  | succ a h => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← extend_parent,h]

def rightAt (t : List ℕ) (a r k : ℕ) : Node :=
  parent^[a] (rep H f (extend H f (leftAt H f t 0 (a+r) k)))

def partner (d : Places) := rightAt H f d.1 d.2.1 d.2.2.1 d.2.2.2

theorem same_image (t : List ℕ) (a r k : ℕ) :
    extend H f (rightAt H f t a r k) = extend H f (leftAt H f t a r k) := by
  rw [rightAt,extend_climb,rep_image,← extend_climb,left_path]

theorem shift_right (t : List ℕ) (a r k : ℕ) :
    parent (rightAt H f t a (r+1) k) = rightAt H f t (a+1) r k := by
  rw [rightAt,rightAt,show a+1+r = a+(r+1) by omega,Function.iterate_succ_apply']

theorem end_pair (t : List ℕ) (a k : ℕ) :
    parent (rightAt H f t a 0 k) = parent (leftAt H f t a 0 k) := by
  change parent _ = root
  rw [← depth_zero,parent_depth,← extend_depth H f (rightAt H f t a 0 k),same_image,extend_depth]
  rfl

theorem climb_real (xs : List ℕ) (a : ℕ) :
    ∃ ys, parent^[a] (realNode xs) = realNode ys := by
  induction a with
  | zero => exact ⟨xs,rfl⟩
  | succ a ih =>
    obtain ⟨ys,hy⟩ := ih
    rw [Function.iterate_succ_apply',hy]
    exact ⟨ys.tail,rfl⟩

theorem climb_extra (t : List ℕ) (j a r k : ℕ) :
    parent^[a] (extra t j (a+r) k) = extra t (j+a) r k := by
  induction a generalizing r with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply',show a+1+r = a+(r+1) by omega,ih]
    rfl

theorem earlier_ancestor (w : Node) (a : ℕ) (t : List ℕ) (b r k : ℕ)
    (eq : parent^[a] (rep H f w) = leftAt H f t b r k) : b < a := by
  have sel : selected H f (rep H f w) := by rw [selected,rep_image]
  rcases e : rep H f w with xs|⟨u,c,s,l⟩ <;> rw [e] at eq sel
  · obtain ⟨ys,h⟩ := climb_real xs a
    rw [h] at eq
    contradiction
  have z := (selected_extra H f sel).1
  subst c
  have depth_eq := congrArg depth eq
  rw [climb] at depth_eq
  change s+1-a = r+1 at depth_eq
  have ar : s = a+r := by omega
  subst s
  change parent^[a] (extra u 0 (a+r) l) = _ at eq
  rw [climb_extra,zero_add] at eq
  have id_eq := congrArg identifier eq
  rw [id_left] at id_eq
  change (u,a+r,l) = slot H f t (b+r) k at id_eq
  have cut : skip H f (u,a+r,l) = 1 := if_pos sel
  rw [leftAt,← id_eq,useSlot,cut] at eq
  have ab : a = 1+b := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj eq)).2).1
  omega

def pairs (inj : Function.Injective f) : Differences (extend H f) Places where
  rep := rep H f
  left := pos H f
  right := partner H f
  age d := d.2.1
  section_eq := rep_image H f
  covers := all_places H f inj
  faithful := pos_injective H f
  same d := same_image H f d.1 d.2.1 d.2.2.1 d.2.2.2
  earlier d e h := earlier_ancestor H f _ d.2.1 e.1 e.2.1 e.2.2.1 e.2.2.2 h

end OnePrime

#print axioms OnePrime.same_image
#print axioms OnePrime.end_pair
#print axioms OnePrime.earlier_ancestor
