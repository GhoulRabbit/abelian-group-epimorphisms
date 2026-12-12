import EpiReduction

/-!
# Continuous, inclusion-rigid codes as subgroups of one countable group
-/

noncomputable section
namespace OnePrime
open Finsupp Filter Topology
open scoped Classical

variable {p : ℕ} [Fact p.Prime] (R : Budget p) (u : Key p)

theorem eventually_colour (G : Reln) (v : Node) :
    ∀ᶠ H : Reln in 𝓝 G, colour H v = colour G v := by
  rcases v with (_|⟨i,xs⟩)|⟨t,a,r,k⟩
  · exact Eventually.of_forall fun _ => rfl
  · let l := i::xs
    have grid : ∀ᶠ H : Reln in 𝓝 G, ∀ a ∈ l.toFinset, ∀ b ∈ l.toFinset, H a b = G a b := by
      apply (eventually_all_finset _).mpr
      intro a _
      apply (eventually_all_finset _).mpr
      intro b _
      have c : Continuous (fun H : Reln => H a b) :=
        (continuous_apply b).comp (continuous_apply a)
      exact c.continuousAt.preimage_mem_nhds ((isOpen_discrete {G a b}).mem_nhds rfl)
    apply grid.mono
    intro H h
    have e : table H l = table G l := by
      apply List.map_inj_left.mpr
      intro a ha
      apply List.map_inj_left.mpr
      intro b hb
      rw [h a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb)]
    change Encodable.encode (table H l) + 1 = Encodable.encode (table G l) + 1
    rw [e]
  · exact Eventually.of_forall fun _ => rfl

theorem eventually_signal (G : Reln) (x : Pair Node) :
    ∀ᶠ H : Reln in 𝓝 G, signal u (diagram H) x = signal u (diagram G) x := by
  have uniform : ∀ᶠ H : Reln in 𝓝 G, ∀ v ∈ x.2.support, colour H v = colour G v :=
    (eventually_all_finset _).mpr (fun v _ => eventually_colour G v)
  apply uniform.mono
  intro H h
  have e : weight (diagram H) x.2 = weight (diagram G) x.2 := by
    ext v
    by_cases a : v ∈ x.2.support
    · simp only [weight_apply,diagram,h v a]
    · simp only [mem_support_iff,not_not] at a
      simp [a]
  simp only [signal,AddMonoidHom.coe_mk,ZeroHom.coe_mk,e]
  rfl

def code (G : Reln) (x : Pair Node) : Bool := decide (x ∈ model R u G)

theorem code_continuous : Continuous (code R u) := by
  apply continuous_pi
  intro x
  apply continuous_iff_continuousAt.mpr
  intro G
  apply (continuousAt_const (y := code R u G x)).congr_of_eventuallyEq
  apply (eventually_signal u G x).mono
  intro H e
  have iff : x ∈ model R u H ↔ x ∈ model R u G := by
    change Safe R x ∧ Integral (signal u (diagram H) x) ↔ _
    rw [e]; rfl
  simp only [code,decide_eq_decide.mpr iff]

theorem inclusion_rigid {G H : Reln} (le : model R u G ≤ model R u H) : G = H := by
  let h := AddSubgroup.inclusion le
  have eq (v : Node) : colour H v = colour G v := by
    apply (recover h).colour v v
    change (single v (1:ℚ)) v ≠ 0
    simp
  funext i j
  have e : Encodable.encode (table H [i,j]) + 1 =
      Encodable.encode (table G [i,j]) + 1 := eq (realNode [i,j])
  have a := Encodable.encode_injective (Nat.add_right_cancel e)
  have b := List.map_inj_left.mp a i (by simp)
  exact (congrArg Prod.snd (List.map_inj_left.mp b j (by simp))).symm

theorem code_injective : Function.Injective (code R u) := by
  intro G H h
  apply inclusion_rigid R u
  intro x hx
  have e := congrFun h x
  simpa [code,hx] using e.symm

end OnePrime

#print axioms OnePrime.code_continuous
#print axioms OnePrime.inclusion_rigid
#print axioms OnePrime.code_injective
