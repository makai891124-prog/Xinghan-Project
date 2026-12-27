import ThirteenSignalFlight

/-! 十步受阻并返回原分组的起点和它的五步像互斥。再加上第一段已有出口的起点。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}

open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}

open Fifteen
variable {η ρ : Bits G v x l c'} {s t : Prop}

open Xinghan.Fixed (Stuck5)
variable {S : List (V → Color)} {d e : V → Color}

def Panel.fullTen (P : Panel G v x l f c) (d : V → Color) :=
  Stuck5 G v x f d ∧ Stuck5 G v x f (P.send d) ∧ P.bounces d

noncomputable def Panel.returns10 (P : Panel G v x l f c) (S : List (V → Color)) :=
  S.filter (fun d => decide (P.fullTen d))

noncomputable def Panel.exits5 (_P : Panel G v x l f c) (S : List (V → Color)) :=
  S.filter (fun d => decide (¬Stuck5 G v x f d))

theorem Panel.returns10_mem (P : Panel G v x l f c) :
    d ∈ P.returns10 S ↔ d ∈ S ∧ P.fullTen d := by simp [returns10]

theorem Panel.exits5_mem (P : Panel G v x l f c) :
    d ∈ P.exits5 S ↔ d ∈ S ∧ ¬Stuck5 G v x f d := by simp [exits5]

theorem Panel.no_successor (P : Panel G v x l f c) (rim : RimLaw (cut G v).edge x)
    (ok : P.legal d) (m : P.fullTen d) : ¬P.fullTen (P.send d) :=
  fun y => P.blocked_pair rim ok m.1 m.2.1 y.2.1 m.2.2 y.2.2

theorem Panel.return_pack (P : Panel G v x l f c) (rim : RimLaw (cut G v).edge x)
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S) :
    (P.returns10 S ++ (P.returns10 S).map P.send).Nodup ∧
      ∀ d ∈ P.returns10 S ++ (P.returns10 S).map P.send, d ∈ S ∧ Stuck5 G v x f d := by
  have f : (P.returns10 S).Nodup := nd.filter _
  have good {a} (m : a ∈ P.returns10 S) : P.legal a :=
    (full _).mp (P.returns10_mem.mp m).1
  have inj := Twin.inject_on_list f P.send (fun _ h _ k e =>
    Fixed.back5_inj P.wheel P.finite (good h).1 (Twin.chart_of_same P.chart (good h).2)
      (P.returns10_mem.mp h).2.1 (good k).1 (Twin.chart_of_same P.chart (good k).2)
      (P.returns10_mem.mp k).2.1 e)
  constructor
  · refine List.nodup_append.mpr ⟨f,inj,?_⟩
    intro a m b j eq
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp j
    have p : P.fullTen (P.send u) := eq ▸ (P.returns10_mem.mp m).2
    exact P.no_successor rim (good n) (P.returns10_mem.mp n).2 p
  intro a h
  rcases List.mem_append.mp h with m|m
  · exact ⟨(P.returns10_mem.mp m).1,(P.returns10_mem.mp m).2.1⟩
  obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
  have h := (P.returns10_mem.mp n).2
  exact ⟨(full _).mpr (P.five_legal (good n) h.1),h.2.1⟩

theorem Panel.ten_bound (P : Panel G v x l f c) (rim : RimLaw (cut G v).edge x)
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S) :
    2 * (P.returns10 S).length + (P.exits5 S).length ≤ S.length := by
  obtain ⟨ld,all⟩ := P.return_pack rim nd full
  have ed : (P.exits5 S).Nodup := nd.filter _
  have k : (P.returns10 S ++ (P.returns10 S).map P.send ++ P.exits5 S).Nodup := by
    refine List.nodup_append.mpr ⟨ld,ed,fun d u e w t => ?_⟩
    exact (P.exits5_mem.mp w).2 (t ▸ (all d u).2)
  have p : (P.returns10 S ++ (P.returns10 S).map P.send ++ P.exits5 S) ⊆ S := by
    intro d h
    exact (List.mem_append.mp h).elim (fun w => (all d w).1) (fun w => (P.exits5_mem.mp w).1)
  have r := k.length_le_of_subset p
  simp only [List.length_append,List.length_map] at r
  omega

end Xinghan.Joint
