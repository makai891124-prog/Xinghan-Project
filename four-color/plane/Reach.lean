import Response

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} [Fintype D] {G : Hypermap D} {b : D → Bool} {u : D → Digit}


/-- Signed inclusion-exclusion is complete for *all* realizations with the
    specified zero-colour class. One starting flux is enough. -/
theorem test_fibre (hu : Flux G b u) {r : List D} (hr : ListsPins G b r)
    (l : List (Parts (bonds G u))) (all : ∀ i, i ∈ l) :
    (∃ v, Flux G b v ∧ Balanced G b v) ↔
    ∃ q, q.Sublist l ∧
      mixed q (product (testRows (matrix G u (switches G u)) (fun _ => 0) r))
        (fun _ => 1) ≠ 0 := by
  have hs : Live (fun _ : Parts (bonds G u) => 1) := fun _ => (show (1 : Digit) ≠ 0 by decide)
  rw [← coefficient_iff _ _ _ hs l all]
  constructor
  · rintro ⟨v,hv,hbal⟩
    obtain ⟨s,h,e⟩ := reach_flux hu hv
    refine ⟨s,h,?_⟩
    intro x hx
    rw [← read_matrix,e]
    exact (balance_list hr v).mp hbal x hx
  · rintro ⟨s,h,he⟩
    refine ⟨_,vary_flux hu (switch_grouped G u) h, (balance_list hr _).mpr ?_⟩
    intro x hx
    rw [read_matrix]
    exact he x hx

theorem listed (hb : Pins G b) : ∃ r : List D, ListsPins G b r := by
  let S := Finset.univ.filter (fun x => b x = true)
  refine ⟨S.toList,?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨x,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩),connect_refl _⟩
  · rintro ⟨y,hy,hc⟩
    have ey := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
    obtain ⟨n,hn⟩ := fconnect_iff_iterate.mp hc
    rw [← hn,hb.constant_on]
    exact ey

def Detected (G : Hypermap D) (b : D → Bool) (u : D → Digit) : Prop :=
  ∃ r, ListsPins G b r ∧
    ∃ q : List (Parts (bonds G u)), q.Nodup ∧
      mixed q (product (testRows (matrix G u (switches G u)) (fun _ => 0) r))
        (fun _ => 1) ≠ 0

theorem detect_balance (hb : Pins G b) (hu : Flux G b u) :
    Detected G b u ↔ ∃ v, Flux G b v ∧ Balanced G b v := by
  constructor
  · rintro ⟨r,hr,q,_,hq⟩
    let l := (Finset.univ : Finset (Parts (bonds G u))).toList
    exact (test_fibre hu hr (q ++ l) (fun i => List.mem_append.mpr
      (Or.inr (Finset.mem_toList.mpr (Finset.mem_univ i))))).mpr
        ⟨q,List.sublist_append_left _ _,hq⟩
  · intro h
    obtain ⟨r,hr⟩ := listed hb
    let V := (Finset.univ : Finset (Parts (bonds G u)))
    obtain ⟨q,hq,e⟩ := (test_fibre hu hr V.toList (fun i =>
      Finset.mem_toList.mpr (Finset.mem_univ i))).mp h
    exact ⟨r,hr,q,V.nodup_toList.sublist hq,e⟩

theorem detected_iff (hp : G.Planar) (h : G.PlainCubic) :
    G.FourColorable ↔ ∃ b u, Pins G b ∧ Flux G b u ∧ Detected G b u := by
  rw [pin_iff hp h]
  constructor
  · rintro ⟨b,u,hb,hu,e⟩
    exact ⟨b,u,hb,hu,(detect_balance hb hu).mpr ⟨u,hu,e⟩⟩
  · rintro ⟨b,u,hb,hu,e⟩
    obtain ⟨v,hv,he⟩ := (detect_balance hb hu).mp e
    exact ⟨b,v,hb,hv,he⟩

end Xinghan.Plane
