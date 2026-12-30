import ForcedPair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

structure FarSlots (R : V → V → Prop) (x i a b e h l : V) : Prop where
  ie : R i e
  ih : R i h
  il : R i l
  eh : ¬ R e h
  el : e ≠ l
  hl : h ≠ l
  left : residual x a b e
  right : residual x a b h
  rest : residual x a b l
  east : ∀ j, R i j → j = x ∨ j = a ∨ j = b ∨ j = e ∨ j = h ∨ j = l

lemma last_slots (z : CriticalNet R S) (hi : i ∈ S) (u : U ⊆ friends R S i)
    (low : 2 ≤ U.card) (high : U.card ≤ 3) :
    ∃ e ∈ U, ∃ h ∈ U, ∃ l ∈ U, ¬ R e h ∧ e ≠ l ∧ h ≠ l ∧ U = {e,h,l} := by
  by_cases d : U.card = 2
  · obtain ⟨e,l,t,rfl⟩ := Finset.card_eq_two.mp d
    exact ⟨e,by simp,e,by simp,l,by simp,fun r => z.simple.diff _ _ r rfl,t,t,by simp⟩
  have three : U.card = 3 := by omega
  have n : ¬ CompleteWithin R U := no_fan_triangle z hi u three
  unfold CompleteWithin at n
  push Not at n
  obtain ⟨e,he,h,hh,d,g⟩ := n
  have pair : ({e,h} : Finset V).card = 2 := Finset.card_pair d
  obtain ⟨l,m,v⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({e,h} : Finset V).card < U.card by omega)
  have q : l ≠ e ∧ l ≠ h := by simpa using v
  refine ⟨e,he,h,hh,l,m,g,q.1.symm,q.2.symm,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset he
    (Finset.insert_subset hh (Finset.singleton_subset_iff.mpr m)))
  rw [three,(Finset.card_eq_three.mpr ⟨e,h,l,d,q.1.symm,q.2.symm,rfl⟩ :
    ({e,h,l} : Finset V).card = 3)]

theorem far_slots (z : CriticalNet R S) (w : LightAt R S x i)
    (k : Shared (asGraph z.simple) x i a b) (ab : a ≠ b) :
    ∃ e h l, FarSlots R x i a b e h l := by
  let B : Finset V := {x,a,b}
  let U := friends R S i \ B
  have xi : R x i := k.xi
  have ix := z.simple.back _ _ xi
  have near (j : V) (r : R i j) : j ∈ friends R S i :=
    friend_mem.mpr ⟨(z.names _ _ r).2,r⟩
  have sub : B ⊆ friends R S i := Finset.insert_subset (near _ ix)
    (Finset.insert_subset (near _ k.ia) (Finset.singleton_subset_iff.mpr (near _ k.ib)))
  have sz : B.card = 3 := Finset.card_eq_three.mpr
    ⟨x,a,b,z.simple.diff _ _ k.xa,z.simple.diff _ _ k.xb,ab,rfl⟩
  have cnt : U.card + B.card = (friends R S i).card :=
    Finset.card_sdiff_add_card_eq_card sub
  have m := (z.names _ _ xi).2
  have p := at_least_five z m
  have q : (friends R S i).card ≤ 6 :=
    w.2.2.elim (fun t => le_trans (Finset.mem_filter.mp t).2.le (by decide))
      (fun t => (Finset.mem_filter.mp t.1).2.le)
  obtain ⟨e,he,h,hh,l,hl,v,b₁,b₂,s⟩ :=
    last_slots z m (U:=U) Finset.sdiff_subset (by omega) (by omega)
  have r (j : V) (u : j ∈ U) : R i j := (friend_mem.mp (Finset.mem_sdiff.mp u).1).2
  have n (j : V) (u : j ∈ U) : residual x a b j := by
    simpa [B,residual] using (Finset.mem_sdiff.mp u).2
  refine ⟨e,h,l,r _ he,r _ hh,r _ hl,v,b₁,b₂,n _ he,n _ hh,n _ hl,?_⟩
  intro j u
  by_cases t : j ∈ B
  · simp only [B,Finset.mem_insert,Finset.mem_singleton] at t
    exact t.imp_right (fun a => a.imp_right Or.inl)
  have d : j ∈ U := Finset.mem_sdiff.mpr ⟨near _ u,t⟩
  rw [s] at d
  exact .inr (.inr (.inr (by simpa using d)))

end Xinghan.Plane
