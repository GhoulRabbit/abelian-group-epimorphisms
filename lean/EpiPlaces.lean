import EpiSlots

/-!
# The same ordered set of free positions for every embedding
-/

noncomputable section
namespace OnePrime
open scoped Classical

abbrev Places := List ℕ × ℕ × ℕ × ℕ

def identifier : Node → TapeId
  | .inl _ => ([],0,0)
  | .inr (t,a,r,k) => (t,a+r,k)

variable (H : Reln) (f : ℕ → ℕ)

def useSlot (v : TapeId) (a r : ℕ) :=
  extra v.1 (skip H f v + a) r v.2.2

def leftAt (t : List ℕ) (a r k : ℕ) :=
  useSlot H f (slot H f t (a+r) k) a r

def pos (d : Places) := leftAt H f d.1 d.2.1 d.2.2.1 d.2.2.2

theorem id_left (t : List ℕ) (a r k : ℕ) :
    identifier (leftAt H f t a r k) = slot H f t (a+r) k := by
  let v := slot H f t (a+r) k
  have e : v.2.1 = skip H f v + (a+r) := slot_length H f t (a+r) k
  change (v.1,skip H f v + a + r,v.2.2) = v
  rw [add_assoc,← e]

theorem pos_injective : Function.Injective (pos H f) := by
  rintro ⟨t,a,r,k⟩ ⟨u,b,s,l⟩ h
  change leftAt H f t a r k = leftAt H f u b s l at h
  have e := congrArg identifier h
  rw [id_left,id_left] at e
  have c := slot_tape H f t (a+r) k
  rw [e,slot_tape] at c
  subst u
  rw [leftAt,leftAt,e] at h
  simp only [useSlot,extra,Sum.inr.injEq,Prod.mk.injEq,add_right_inj] at h
  obtain ⟨_,rfl,rfl,_⟩ := h
  rw [read_slot H f _ _ _ _ e]

theorem all_places (inj : Function.Injective f) (w : Node)
    (ne : rep H f (extend H f w) ≠ w) : ∃ d, pos H f d = w := by
  rcases w with xs|⟨t,a,r,k⟩
  · exact (ne (rep_real H f inj xs)).elim
  let v := (t,a+r,k)
  have le : skip H f v ≤ a := by
    unfold skip
    split
    next sel =>
      by_cases z : a = 0
      · subst a
        exact (ne (by simpa [v,selected,extra] using sel)).elim
      · omega
    · omega
  let b := a - skip H f v
  let w' := v.1.drop (skip H f v)
  have length : v.2.1 = skip H f v + (b+r) := by
    change a+r = _
    dsimp only [b]
    omega
  let code : Slot H f w' (b+r) := ⟨v,rfl,length⟩
  obtain ⟨l,hl⟩ := (book H f w' (b+r)).surjective code
  have e : slot H f w' (b+r) l = v := congrArg Subtype.val hl
  refine ⟨(w',b,r,l),?_⟩
  change leftAt H f w' b r l = _
  rw [leftAt,e,useSlot,show skip H f v + b = a by exact Nat.add_sub_of_le le]

theorem paint_left (G : Reln) (t : List ℕ) (a r k : ℕ) :
    colour G (leftAt H f t a r k) = t.getD a 0 + 1 := by
  let v := slot H f t (a+r) k
  change v.1.getD (skip H f v + a) 0 + 1 = _
  have e : v.1.drop (skip H f v) = t := slot_tape H f t (a+r) k
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD (l:=t),← e,List.getElem?_drop]

theorem shift_left (t : List ℕ) (a r k : ℕ) :
    parent (leftAt H f t a (r+1) k) = leftAt H f t (a+1) r k := by
  rw [leftAt,leftAt,show a+1+r = a+(r+1) by omega]
  simp only [useSlot,extra,parent,add_assoc]

theorem left_path (t : List ℕ) (a r k : ℕ) :
    parent^[a] (leftAt H f t 0 (a+r) k) = leftAt H f t a r k := by
  induction a generalizing r with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply',show a+1+r = a+(r+1) by omega,ih,shift_left]

end OnePrime

#print axioms OnePrime.pos_injective
#print axioms OnePrime.all_places
#print axioms OnePrime.left_path
