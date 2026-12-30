import HighestMoment

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

def firstMap (f : V → Hue) : V → Bool := fun v => (f v).1

def sameEdges (E : Finset (V × V)) (p : V → Bool) :=
  E.filter (fun e => p e.1 = p e.2)

def sameChain (E : Finset (V × V)) (p : V → Bool) :=
  connect (viaEdges (sameEdges E p))

variable {p : V → Bool} {v w : V}

lemma edge_same : viaEdges (sameEdges E p) v w ↔ viaEdges E v w ∧ p v = p w := by
  unfold viaEdges sameEdges
  simp only [Finset.mem_filter]
  constructor
  · rintro (⟨m,t⟩|⟨m,t⟩)
    · exact ⟨.inl m,t⟩
    · exact ⟨.inr m,t.symm⟩
  · rintro ⟨m|m,t⟩
    · exact .inl ⟨m,t⟩
    · exact .inr ⟨m,t.symm⟩

lemma chain_value (t : sameChain E p v w) : p v = p w := by
  induction t with
  | refl => rfl
  | tail _ e ih => exact ih.trans (edge_same.mp e).2

lemma chain_flip {L : V → Prop} (s : whole (sameChain E p) L)
    (m : unlike E f) (q : firstMap f = p) : unlike E (flipInk L f) := by
  rintro ⟨v,w⟩ t r
  have h : (f v).1 = (f w).1 := by
    have rr := congrArg Prod.fst r
    exact rr
  have e : p v = p w := by rw [←q]; exact h
  have g : sameChain E p v w := connect_of_rel (edge_same.mpr ⟨.inl t,e⟩)
  have j : sameChain E p w v := connect_of_rel (edge_same.mpr ⟨.inr t,e.symm⟩)
  have u : L v ↔ L w := ⟨s g,s j⟩
  have k : flipInk L f v = flipInk L f w := r
  apply m (v,w) t
  apply Prod.ext h
  have a := congrArg Prod.snd k
  change (f v).2 = (f w).2
  by_cases d : L w <;> simpa [flipInk,u,d] using a

variable [Fintype V]

def rowsAt (E : Finset (V × V)) (p : V → Bool) :=
  (validRows E).filter (fun f => firstMap f = p)

lemma rows_flip (E : Finset (V × V)) (p : V → Bool) :
    FlipTable (sameChain E p) (rowsAt E p) := by
  refine ⟨symmetric_parts (fun _ _ h => h.symm),?_,?_⟩
  · intro f m i j t
    have k := (Finset.mem_filter.mp m).2
    have y := chain_value t
    rw [← k] at y
    exact y
  · intro L s f m
    obtain ⟨t,k⟩ := Finset.mem_filter.mp m
    have h := (Finset.mem_filter.mp t).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,chain_flip s h k⟩,k⟩

lemma same_slice (h : diskMoment P u (validRows E) ≠ 0) :
    ∃ p, diskMoment P u (rowsAt E p) ≠ 0 := by
  have r : (∑ p, diskMoment P u (rowsAt E p)) ≠ 0 := by
    rw [show (∑ p, diskMoment P u (rowsAt E p)) = diskMoment P u (validRows E) from
      Finset.sum_fiberwise _ firstMap (diskRead P u)]
    exact h
  obtain ⟨p,_,q⟩ := Finset.exists_ne_zero_of_sum_ne_zero r
  exact ⟨p,q⟩

end Xinghan.Plane
