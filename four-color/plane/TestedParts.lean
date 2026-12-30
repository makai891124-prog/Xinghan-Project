import MaskGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}
variable {T : Tables V} {Z : V → Prop} {M : V → Prop}
variable [Fintype V]

def cutAt (R : V → V → Prop) (x i : V) : Finset (V × V) :=
  Finset.univ.filter (fun e => R e.1 e.2 ∧ ¬ ((e.1 = x ∧ e.2 = i) ∨ (e.1 = i ∧ e.2 = x)))

lemma cut_gap (R : V → V → Prop) (x i : V) : GapList R x i (cutAt R x i) := by
  refine ⟨fun _ h => (Finset.mem_filter.mp h).2.1,?_⟩
  intro j k h
  by_cases m : (j = x ∧ k = i) ∨ (j = i ∧ k = x)
  · exact .inr (.inr m)
  · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,m⟩)

theorem restore_edges (p : OnePair R x i K) (e : Remnant R K E)
    (m : staged K b f) (s : unlike E f) :
    unlike (cutAt R x i) f ∧ E ⊆ cutAt R x i := by
  constructor
  · rintro ⟨j,l⟩ h t
    obtain ⟨u,w⟩ := (Finset.mem_filter.mp h).2
    by_cases c : j ∈ K
    · exact w (p.only _ c _ ((m.2 _).mp (t.symm.trans ((m.2 j).mpr c))) u)
    have d : l ∉ K := fun q => c ((m.2 _).mp (t.trans ((m.2 l).mpr q)))
    exact (e.full j l c d u).elim (fun q => s _ q t) (fun q => s _ q t.symm)
  · intro l h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.sound _ h, ?_⟩
    rintro (t|t)
    · exact (e.outside _ h).1 (t.1.symm ▸ p.left)
    · exact (e.outside _ h).1 (t.1.symm ▸ p.right)

theorem full_of_tests (solution : TestedGoal) : AllPartsGoal := by
  intro V _ R S h
  obtain ⟨x,i,a,b,K,E,H,k,ne,p,e,c,d,t⟩ := solution R S h
  have ha := neighbour_clear p k.xa (h.simple.diff _ _ k.ia)
  have hb := neighbour_clear p k.xb (h.simple.diff _ _ k.ib)
  obtain ⟨f,hf,w⟩ := link_from_sum ha hb d (v:=red) (by decide) (by decide) t
  obtain ⟨m,s⟩ := batch_mem.mp hf
  obtain ⟨u,l⟩ := discard_tests c e.outside m (edge_list_iff.mpr s) w
  obtain ⟨j,q⟩ := restore_edges p e m u
  have r : colourRoute (cutAt R x i) a b red f := by
    clear w hf u j k ne c t hb m
    induction l with
    | start t => exact .start t
    | step _ e t ih => exact ih.step (e.imp (fun x => q x) (fun x => q x)) t
  obtain ⟨M,mx⟩ := (all_masks_iff _ _ _ _ _).mpr
    ⟨f,j,(m.2 x).mpr p.left,(m.2 i).mpr p.right,m.1,r⟩
  exact ⟨x,i,a,b,_,M,k,ne,cut_gap R x i,mx⟩

theorem full_of_spanning (solution : SpanningGoal) : AllPartsGoal :=
  full_of_tests (tested_of_spanning solution)

end Xinghan.Plane
