import EpiFrame
import Mathlib.Computability.Primrec
import Mathlib.Data.List.Range

/-!
# Tuple vertices and a universal family of finite chains

Lists are in reverse chronological order. A chain vertex has a tape of
colours, age from the tip, distance to the root minus one, and copy number.
-/

noncomputable section
namespace OnePrime
open Encodable

abbrev Reln := ℕ → ℕ → Bool

structure Embeds (G H : Reln) (f : ℕ → ℕ) : Prop where
  inj : Function.Injective f
  edge : ∀ i j, H (f i) (f j) = G i j

def table (G : Reln) (xs : List ℕ) :=
  xs.map fun i => xs.map fun j => (decide (i = j), G i j)

theorem table_map (H : Reln) (f : ℕ → ℕ) (xs : List ℕ) :
    table H (xs.map f) =
      xs.map (fun i => xs.map fun j => (decide (f i = f j), H (f i) (f j))) := by
  simp [table,List.map_map,Function.comp_def]

theorem match_table {G H : Reln} {f : ℕ → ℕ} (h : Embeds G H f) (xs : List ℕ) :
    table H (xs.map f) = table G xs := by
  simp [table_map,table,List.map_map,Function.comp_def,h.inj.eq_iff,h.edge]

theorem recover_edges {G H : Reln} {f : ℕ → ℕ}
    (e : ∀ n, table H ((List.range (n+1)).reverse.map f) =
       table G (List.range (n+1)).reverse) : Embeds G H f := by
  have pair (i j : ℕ) : (decide (f i = f j), H (f i) (f j)) = (decide (i = j), G i j) := by
    have h := e (i+j)
    rw [table_map,table] at h
    have a : i ∈ (List.range (i+j+1)).reverse := by rw [List.mem_reverse,List.mem_range]; omega
    have b : j ∈ (List.range (i+j+1)).reverse := by rw [List.mem_reverse,List.mem_range]; omega
    exact List.map_inj_left.mp (List.map_inj_left.mp h i a) j b
  constructor
  · intro i j cij
    have h : decide (f i = f j) = decide (i = j) := congrArg Prod.fst (pair i j)
    simpa [cij] using h.symm
  · exact fun i j => congrArg Prod.snd (pair i j)

abbrev Node := List ℕ ⊕ (List ℕ × ℕ × ℕ × ℕ)
abbrev realNode (xs : List ℕ) : Node := .inl xs
abbrev root : Node := realNode []
abbrev extra (t : List ℕ) (a r k : ℕ) : Node := .inr (t,a,r,k)

def parent : Node → Node
  | .inl xs => realNode xs.tail
  | .inr (_,_,0,_) => root
  | .inr (t,a,r+1,k) => extra t (a+1) r k

def depth : Node → ℕ
  | .inl xs => xs.length
  | .inr (_,_,r,_) => r+1

def colour (G : Reln) : Node → ℕ
  | .inl [] => 0
  | .inl (i :: xs) => encode (table G (i :: xs)) + 1
  | .inr (t,a,_,_) => t.getD a 0 + 1

def diagram (G : Reln) : Frame Node := ⟨colour G,parent⟩

theorem colour_zero (G : Reln) (w : Node) : colour G w = 0 ↔ w = root := by
  rcases w with (_|⟨i,xs⟩)|⟨t,a,r,k⟩ <;> simp [colour,root,realNode]

theorem depth_zero (w : Node) : depth w = 0 ↔ w = root := by
  rcases w with xs|⟨t,a,r,k⟩ <;> simp [depth,root,realNode]

theorem parent_depth (w : Node) : depth (parent w) = depth w - 1 := by
  rcases w with xs|⟨t,a,(_|r),k⟩ <;> simp [parent,depth,root,realNode,extra]

theorem climb (w : Node) (n : ℕ) : depth (parent^[n] w) = depth w - n := by
  induction n with
  | zero => simp
  | succ n h => rw [Function.iterate_succ_apply',parent_depth,h]; omega

end OnePrime

#print axioms OnePrime.match_table
#print axioms OnePrime.recover_edges
#print axioms OnePrime.climb
