import FifteenThin

/-!
排除 θ 的几何依据。盘内同向重用违反有向边唯一性，反向重用违反最短性。
封口五片各自使用不同的外缘，且只有它们经过中心。
-/

namespace Xinghan.Marked
open Classical
open Xinghan.Reduction
open Xinghan.Ten (Face Edge sides)
open Xinghan.Shadow (Seat)
open Xinghan.Joint
open Xinghan.Joint.Eliminate (validFaces)

variable {V : Type} {G : Graph V} {v x y u : V} {Y : Seat → V} {s : List V}
  {fs ts : List (Face V)} {t w : Face V}

def SameSites (t w : Face V) := ∀ x, Hit t x ↔ Hit w x

theorem sites_order {t : Face V} (e : x ≠ y) (f : y ≠ u) (g : u ≠ x)
    (a : Hit t x) (b : Hit t y) (c : Hit t u) : Core.swings t x y u ∨ Core.swings t x u y := by
  rcases t with ⟨i,j,k⟩
  simp only [Hit] at a b c
  simp only [Core.swings,Prod.mk.injEq]
  grind only

theorem disk_separated (m : Completion.scene G s v Y fs)
    (sub : ts ⊆ fs) (h : (ts.flatMap sides).Nodup) :
    ts.Pairwise (fun i j => ¬ SameSites i j) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    rcases t with ⟨i,j,k⟩
    rw [List.flatMap_cons,List.nodup_append] at h
    have l : ts ⊆ fs := fun _ x => sub (List.mem_cons_of_mem _ x)
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih l h.2.1⟩
    intro w hw same
    have mt := sub List.mem_cons_self
    obtain ⟨a,b,c⟩ := m.shortest.1.1 _ mt
    have ij : i ≠ j := fun e => G.irr _ (e ▸ a.1)
    have jk : j ≠ k := fun e => G.irr _ (e ▸ b.1)
    have ki : k ≠ i := fun e => G.irr _ (e ▸ c.1)
    rcases sites_order ij jk ki ((same i).mp (.inl rfl)) ((same j).mp (.inr (.inl rfl)))
        ((same k).mp (.inr (.inr rfl))) with p|p
    · have e : (i,j) ∈ sides w := by rcases p with rfl|rfl|rfl <;> simp [sides]
      exact h.2.2 (i,j) List.mem_cons_self _ (List.mem_flatMap.mpr ⟨_,hw,e⟩) rfl
    exact Core.no_reverse m.shortest (Surgery.rim_clean m.wheel) (.inl mt) (p.face (l hw))

theorem seal_separated (m : Completion.scene G s v Y fs) :
    (sealedFaces v Y fs).Pairwise (fun i j => ¬ SameSites i j) := by
  have sep := disk_separated m (List.Subset.refl _) (SmallControl.sides_once m.wheel m.shortest)
  have out (i : Seat) : Y i ≠ v := (m.wheel.edge i).2.1
  have inj : Function.Injective Y := by
    have h := m.wheel.rim.1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at h
    intro i j e
    cases i <;> cases j <;> grind only
  rw [sealedFaces,List.pairwise_append,List.pairwise_map]
  refine ⟨?_,sep,?_⟩
  · have nd : seats.Nodup := by decide
    apply List.Pairwise.imp _ nd
    intro i j h eq
    have a := (eq (Y i)).mp (.inr (.inr rfl))
    have b := (eq (Y j)).mpr (.inr (.inr rfl))
    have k : i = Shadow.next j := inj ((a.resolve_left (out i)).resolve_right (fun t => h (inj t)))
    have l : j = Shadow.next i := inj ((b.resolve_left (out j)).resolve_right (fun t => h (inj t).symm))
    have n : ∀ a₀ : Seat, Shadow.next (Shadow.next a₀) ≠ a₀ := by intro a₀; cases a₀ <;> decide
    exact n i (by rw [← l,← k])
  intro t ht w hw eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  have a : Hit w v := (eq v).mp (.inl rfl)
  obtain ⟨b,c,d⟩ := m.shortest.1.1 w hw
  rcases a with e|e|e
  · exact b.2.1 e.symm
  · exact c.2.1 e.symm
  exact d.2.1 e.symm

theorem inside_key {i j : V} (s : List V) (w : Face V) (h : key s i j = key s w.1 w.2.1) :
    Hit w i := by
  rcases canon_eq s (i := (i,j)) (j := (w.1,w.2.1)) h with e|e
  · exact .inl (congrArg Prod.fst e)
  exact .inr (.inl (congrArg Prod.fst e))

theorem port_site {i j : V} (s : List V) (w : Face V)
    (h : Hit (dualStar s w) (key s i j)) : Hit w i := by
  rcases w with ⟨a,b,c⟩
  rcases h with h|h|h
  · exact inside_key s (a,b,c) h
  · exact (hit_cycle _ _ _ _).mpr (inside_key s (b,c,a) h)
  exact (hit_cycle _ _ _ _).mpr ((hit_cycle _ _ _ _).mpr (inside_key s (c,a,b) h))

theorem twin_sites (s : List V) (a : Surgery.realFace G t)
    (h : Twin (dualStar s t) (dualStar s w)) : SameSites t w := by
  rcases t with ⟨i,j,k⟩
  obtain ⟨x,y,u⟩ := a
  have ij : i ≠ j := fun e => G.irr _ (e ▸ x)
  have jk : j ≠ k := fun e => G.irr _ (e ▸ y)
  have ki : k ≠ i := fun e => G.irr _ (e ▸ u)
  have z := sites_order ij jk ki (port_site s w (j := j) h.1) (port_site s w (j := k) h.2.1)
    (port_site s w (j := i) h.2.2)
  rcases z with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> intro r <;> simp only [Hit] <;> grind only

theorem web_no_theta (m : Completion.scene G s v Y fs) : NoTheta (web s v Y fs) := by
  have sep : (web s v Y fs).Pairwise (fun a b => ¬ Twin a b ∧ ¬ Twin b a) := by
    rw [web,dual,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (seal_separated m)
    intro i j a b h
    exact ⟨fun z => h (twin_sites s (seal_real m _ a) z),
      fun z => h (fun x => (twin_sites s (seal_real m _ b) z x).symm)⟩
  intro l i r eq j mem
  rw [eq,List.pairwise_append] at sep
  rcases List.mem_append.mp mem with k|k
  · exact (sep.2.2 _ k _ List.mem_cons_self).2
  exact ((List.pairwise_cons.mp sep.2.1).1 _ k).1

end Xinghan.Marked
