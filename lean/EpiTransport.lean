import EpiGroup

/-!
# Surjective maps of frames give group epimorphisms

A section of the vertices need not commute with the parent operator. Lift
the two vectors first, repair integrality in the first vector and finally
lift the remaining error, whose second vector is zero.
-/

noncomputable section
namespace OnePrime
open Finsupp
variable {p : ℕ} [Fact p.Prime] {V W : Type}
variable (R : Budget p) (u : Key p) {A : Frame V} {B : Frame W}

theorem repair (z : V →₀ ℚ_[p]) :
    ∃ c : Vec V, (∀ i, c i ∈ R.allowed) ∧ Integral (z - scalar p c) := by
  induction z using Finsupp.induction_linear with
  | zero =>
    refine ⟨0,fun _ => R.allowed.zero_mem,?_⟩
    simpa only [map_zero,sub_zero] using Small.zero (V := V) (p := p) 0
  | add a b ha hb =>
    obtain ⟨c,hc,ac⟩ := ha
    obtain ⟨d,hd,bd⟩ := hb
    refine ⟨c+d,fun i => R.allowed.add_mem (hc i) (hd i),?_⟩
    rw [map_add,add_sub_add_comm]
    exact ac.add bd
  | single i x =>
    obtain ⟨q,hq,h⟩ := approximate_any R x
    refine ⟨single i q,?_,?_⟩
    · intro j
      by_cases e : i = j
      · subst j; rwa [single_eq_same]
      · rw [single_eq_of_ne e]; exact R.allowed.zero_mem
    · rw [scalar_single,← single_sub]
      exact Small.singleton i (by simpa only [tiny,pow_zero] using h)

theorem send_mem {f : V → W} (h : Respects A B f) {x : Pair V}
    (hx : x ∈ group R u A) : shove f x ∈ group R u B := by
  refine ⟨Safe.push hx.1 f,?_⟩
  rw [signal_natural u h]
  exact Small.push hx.2 f

theorem send_constant (g : W → V) {x : Pair W} (hx : x ∈ group R u B)
    (hz : x.2 = 0) : shove g x ∈ group R u A := by
  obtain ⟨x,y⟩ := x
  change y = 0 at hz
  subst y
  refine ⟨Safe.push hx.1 g,?_⟩
  have a : Integral (signal u B (x,0)) := hx.2
  rw [signal_base] at a
  change Integral (signal u A (mapDomain g x,mapDomain g 0))
  rw [mapDomain_zero,signal_base,scalar_natural]
  exact a.push g

def send {f : V → W} (h : Respects A B f) : group R u A →+ group R u B where
  toFun x := ⟨shove f x.val,send_mem R u h x.property⟩
  map_zero' := Subtype.ext (map_zero (shove f))
  map_add' x y := Subtype.ext (map_add (shove f) x.val y.val)

theorem send_surjective {f : V → W} (h : Respects A B f) (onto : Function.Surjective f) :
    Function.Surjective (send R u h) := by
  obtain ⟨g,hg⟩ := onto.hasRightInverse
  intro y
  let z := shove g y.val
  have sz : Safe R z := Safe.push y.property.1 g
  obtain ⟨c,hc,ac⟩ := repair R (signal u A z)
  let z' := z - (c,0)
  have hz' : z' ∈ group R u A := by
    refine ⟨⟨fun i => R.allowed.sub_mem (sz.1 i) (hc i),
      fun i => R.allowed.sub_mem (sz.2 i) R.allowed.zero_mem⟩,?_⟩
    rwa [show z' = z - (c,0) from rfl,map_sub,signal_base]
  let e := y.val - shove f z'
  have he : e ∈ group R u B := (group R u B).sub_mem y.property (send_mem R u h hz')
  have ez : e.2 = 0 := by
    dsimp only [e,z',z]
    rw [map_sub,shove_section hg]
    simp
  have good : shove g e ∈ group R u A := send_constant R u g he ez
  refine ⟨⟨z'+shove g e,(group R u A).add_mem hz' good⟩,Subtype.ext ?_⟩
  change shove f (z'+shove g e) = y.val
  rw [map_add,shove_section hg,show e = y.val - shove f z' from rfl]
  abel

end OnePrime

#print axioms OnePrime.repair
#print axioms OnePrime.send_constant
#print axioms OnePrime.send_surjective
