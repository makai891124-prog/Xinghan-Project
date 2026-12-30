import RimProbeCap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {R L : V → V → Prop} {a b c d x i j : V} {U S K W : Finset V}
variable {H J : Prop → Prop → Prop}
variable {u : Fin 4 → V} {f g : V → Hue}
variable {Q : V → V → Prop}

def fourSet (u : Fin 4 → V) := Finset.univ.image u

lemma four_in_set (u : Fin 4 → V) (r : Fin 4) : u r ∈ fourSet u :=
  Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩

lemma four_mem : a ∈ fourSet u ↔ a = u 0 ∨ a = u 1 ∨ a = u 2 ∨ a = u 3 := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    match i with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl rfl)
    | 2 => exact .inr (.inr (.inl rfl))
    | 3 => exact .inr (.inr (.inr rfl))
  intro h
  rcases h with rfl|rfl|rfl|rfl
  · exact four_in_set _ 0
  · exact four_in_set _ 1
  · exact four_in_set _ 2
  · exact four_in_set _ 3

lemma SquareBand.support (z : CriticalNet R S) (h : SquareBand R u) : fourSet u ⊆ S := by
  intro i m
  rcases four_mem.mp m with rfl|rfl|rfl|rfl
  · exact (z.names _ _ h.first).1
  · exact (z.names _ _ h.first).2
  · exact (z.names _ _ h.third).1
  · exact (z.names _ _ h.third).2

lemma small_edge (z : CriticalNet R S) (ks : K ⊆ S) (g : R a b)
    (m : ∀ i ∈ K, i = a ∨ i = b ∨ i = c) : ¬ separatedBy R S K := by
  apply no_almost_clique z ks (t:=c)
  have f (i : V) (h : i ∈ K.erase c) : i = a ∨ i = b := by
    obtain ⟨t,e⟩ := Finset.mem_erase.mp h
    exact (m i e).imp_right (fun r => r.resolve_right t)
  intro i hi j hj d
  rcases f i hi with rfl|rfl <;> rcases f j hj with rfl|rfl
  · exact (d rfl).elim
  · exact g
  · exact z.simple.back _ _ g
  · exact (d rfl).elim

lemma SquareBand.tight (z : CriticalNet R S) (h : SquareBand R u) :
    exactFence R S (fourSet u) := by
  intro J t
  have js := t.1.trans (h.support z)
  obtain ⟨v,w,n⟩ := Finset.exists_of_ssubset t
  have m (i) (p : i ∈ J) := four_mem.mp (t.1 p)
  rcases four_mem.mp w with rfl|rfl|rfl|rfl
  · exact small_edge z js h.second (c:=u 3) (fun i p => (m i p).resolve_left (fun e => n (e ▸ p)))
  · apply small_edge z js h.third (c:=u 0)
    intro i p
    rcases m i p with e|e|e|e
    · exact .inr (.inr e)
    · exact (n (e ▸ p)).elim
    · exact .inl e
    · exact .inr (.inl e)
  · apply small_edge z js h.first (c:=u 3)
    intro i p
    exact (m i p).imp_right (fun k => k.imp_right (fun v => v.resolve_left (fun e => n (e ▸ p))))
  apply small_edge z js h.first (c:=u 2)
  intro i p
  exact (m i p).imp_right (fun k => k.imp_right (fun v => v.resolve_right (fun e => n (e ▸ p))))

end Frontier

end Xinghan.Plane
