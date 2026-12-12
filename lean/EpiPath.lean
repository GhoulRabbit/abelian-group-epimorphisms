import EpiTuples

/-!
# Extracting an induced embedding in the presence of cancellation
-/

noncomputable section
namespace OnePrime
open Encodable

def spine (n : ℕ) : Node := realNode (List.range n).reverse

theorem spine_next (n : ℕ) : spine (n+1) = realNode (n :: (List.range n).reverse) := by
  simp [spine,List.range_succ]

theorem spine_parent (n : ℕ) : parent (spine (n+1)) = spine n := by
  rw [spine_next]
  rfl

variable {G H : Reln}

theorem follow (M : Matrix (diagram G) (diagram H)) (hr : M.row root root ≠ 0) :
    ∃ w : ℕ → Node, w 0 = root ∧ (∀ n, parent (w (n+1)) = w n) ∧
      ∀ n, colour H (w n) = colour G (spine n) := by
  let E (n : ℕ) := {v // M.row (spine n) v ≠ 0}
  have step (n : ℕ) (x : E n) : ∃ y : E (n+1), parent y.val = x.val := by
    have a : M.row ((diagram G).parent (spine (n+1))) x.val ≠ 0 := by
      change M.row (parent (spine (n+1))) x.val ≠ 0
      rw [spine_parent]
      exact x.property
    obtain ⟨k,hk,h⟩ := M.child _ a
    exact ⟨⟨k,h⟩,hk⟩
  let w : ∀ n, E n := Nat.rec (motive := E) ⟨root,hr⟩ (fun n z => (step n z).choose)
  exact ⟨fun n => (w n).val,(colour_zero H _).mp (M.colour _ _ (w 0).property),fun n => (step n (w n)).choose_spec,
    fun n => M.colour _ _ (w n).property⟩

theorem no_extra {w : ℕ → Node} (pr : ∀ n, parent (w (n+1)) = w n)
    (a n : ℕ) (t : List ℕ) (r k : ℕ) : w n ≠ extra t a r k := by
  induction a generalizing n t r k with
  | zero =>
    intro bad
    have h := (pr n).trans bad
    rcases e : w (n+1) with xs|⟨u,b,(_|s),m⟩ <;> rw [e] at h <;>
      simp [parent,root,realNode,extra] at h
  | succ a ih =>
    intro bad
    have h := (pr n).trans bad
    rcases e : w (n+1) with xs|⟨u,b,(_|s),m⟩ <;> rw [e] at h <;>
      simp [parent,root,realNode,extra] at h
    exact ih (n+1) u (s+1) m (by rw [e,show b = a from h.2.1])

theorem extract (M : Matrix (diagram G) (diagram H)) (hr : M.row root root ≠ 0) :
    ∃ f, Embeds G H f := by
  obtain ⟨w,z,pr,cl⟩ := follow M hr
  have real (n : ℕ) : ∃ xs, w n = realNode xs := by
    rcases e : w n with xs|⟨t,a,r,k⟩
    · exact ⟨xs,rfl⟩
    · exact (no_extra pr a n t r k e).elim
  choose xs eq using real
  have grow (n : ℕ) : ∃ i, xs (n+1) = i :: xs n := by
    have h := pr n
    have c := cl (n+1)
    rw [eq,eq] at h
    rw [eq,spine_next] at c
    cases e : xs (n+1) with
    | nil => simp [e,colour,realNode] at c
    | cons i l =>
      simp [parent,realNode,e] at h
      exact ⟨i,by rw [h]⟩
  choose f hf using grow
  have right (n : ℕ) : xs n = (List.range n).reverse.map f := by
    induction n with
    | zero => simpa [root,realNode,z] using (eq 0).symm
    | succ n ih => rw [hf,ih]; simp [List.range_succ]
  refine ⟨f,recover_edges ?_⟩
  intro n
  have c := cl (n+1)
  rw [eq,right,spine] at c
  apply encode_injective
  simpa only [List.range_succ,List.reverse_append,List.reverse_singleton,List.cons_append,
    List.nil_append,List.map_cons,realNode,colour,add_left_inj] using c

end OnePrime

#print axioms OnePrime.follow
#print axioms OnePrime.no_extra
#print axioms OnePrime.extract
