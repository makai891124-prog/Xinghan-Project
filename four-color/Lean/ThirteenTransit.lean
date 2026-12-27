import ThirteenTogether

/-!
# 只统计确实走完第一次五步的起点

此后的计数不预设没有双重复用。每一条纳入统计的连接都有一份
Stuck5 见证。没有这份见证的行绝不能送进时间约束。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}

noncomputable def Panel.traffic (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  P.space.filter (fun d => decide (Stuck5 G v x f d ∧ P.send d ∈ Q.space))

noncomputable def Panel.arrivals (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  (P.traffic Q).map P.send

theorem Panel.traffic_spec (P : Panel G v x l f c) (Q : Panel G v x l f c') :
    d₁ ∈ P.traffic Q ↔ d₁ ∈ P.space ∧ Stuck5 G v x f d₁ ∧ P.send d₁ ∈ Q.space := by
  simp [traffic]

theorem Panel.send_five (P : Panel G v x l f c)
    (m : p₁ ∈ P.space) (jam : Stuck5 G v x f p₁) :
    P.legal (P.send p₁) ∧ mask (P.send p₁) ≠ mask c := by
  obtain ⟨⟨ok,pin⟩,g⟩ := P.space_spec.mp m
  have ch := Twin.chart_of_same P.chart pin
  obtain ⟨ok',pin'⟩ := Fixed.back5_valid P.wheel P.finite ok ch jam
  obtain ⟨⟨i,_,lost⟩,_⟩ := Twin.endpoint_loss P.wheel P.finite ok ch P.pair jam
  exact ⟨⟨ok',fun j k => (pin' j k).trans (pin j k)⟩,
    fun e => lost (congrFun (e.trans g.symm) i)⟩

theorem Panel.inject_five (P : Panel G v x l f c)
    (m : p₁ ∈ P.space) (j : Stuck5 G v x f p₁) (n : p₂ ∈ P.space)
    (k : Stuck5 G v x f p₂) (eq : P.send p₁ = P.send p₂) : p₁ = p₂ :=
  let a := (P.space_spec.mp m).1
  let b := (P.space_spec.mp n).1
  Fixed.back5_inj P.wheel P.finite a.1 (Twin.chart_of_same P.chart a.2) j
    b.1 (Twin.chart_of_same P.chart b.2) k eq

theorem Panel.traffic_nd (P : Panel G v x l f c) (Q : Panel G v x l f c') :
    (P.traffic Q).Nodup := P.space_nd.filter _

theorem Panel.arrivals_nd (P : Panel G v x l f c) (Q : Panel G v x l f c') :
    (P.arrivals Q).Nodup :=
  Twin.inject_on_list (P.traffic_nd Q) _ (fun _ m _ n =>
    P.inject_five ((P.traffic_spec Q).mp m).1 ((P.traffic_spec Q).mp m).2.1
      ((P.traffic_spec Q).mp n).1 ((P.traffic_spec Q).mp n).2.1)

theorem Panel.arrivals_sub (P : Panel G v x l f c) (Q : Panel G v x l f c') :
    P.arrivals Q ⊆ Q.space := by
  intro d m
  obtain ⟨_,k,rfl⟩ := List.mem_map.mp m
  exact ((P.traffic_spec Q).mp k).2.2

theorem Panel.traffic_cap (P : Panel G v x l f c) (Q : Panel G v x l f c') :
    (P.traffic Q).length ≤ Q.space.length := by
  simpa only [arrivals,List.length_map] using
    (P.arrivals_nd Q).length_le_of_subset (P.arrivals_sub Q)

theorem overlap_lists {X : Type} {S M N : List X} (hm : M.Nodup) (hn : N.Nodup)
    (a : M ⊆ S) (b : N ⊆ S) (lt : S.length < M.length + N.length) :
    ∃ x, x ∈ M ∧ x ∈ N := by
  apply byContradiction
  intro no
  have nd := List.nodup_append.mpr ⟨hm,hn,fun i m _ n k => no ⟨i,m,k.symm ▸ n⟩⟩
  have sub : M ++ N ⊆ S := fun _ h => (List.mem_append.mp h).elim (fun m => a m) (fun m => b m)
  have := nd.length_le_of_subset sub
  rw [List.length_append] at this
  omega

theorem Panel.majority (P : Panel G v x l f c)
    (nd : M.Nodup) (sub : M ⊆ P.space) (big : P.space.length < 2*M.length)
    (u : V) (k : Ink) : P.can u k ↔ ∃ d ∈ M, d u = f k := by
  constructor
  · rintro ⟨σ,e⟩
    obtain ⟨N,n,h,g,c⟩ := P.large_slice σ u
    obtain ⟨d,m,l⟩ := overlap_lists nd n sub h (by omega)
    exact ⟨d,m,(c _ l).trans e⟩
  rintro ⟨d,m,e⟩
  obtain ⟨σ,rfl⟩ := P.space_code (sub m)
  exact ⟨σ,e⟩

def Panel.tilt (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  P.space.length < 2*(P.traffic Q).length ∧ Q.space.length < 2*(P.traffic Q).length

theorem Panel.join_live (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (big : Q.space.length < (P.traffic Q).length + (Q.traffic P).length) : ∃ σ, P.live σ := by
  have a := P.arrivals_sub Q
  have b : Q.traffic P ⊆ Q.space := List.filter_sublist.subset
  have lt : Q.space.length < (P.arrivals Q).length + (Q.traffic P).length := by
    rw [arrivals,List.length_map]
    exact big
  obtain ⟨d,m,n⟩ := overlap_lists (P.arrivals_nd Q) (Q.traffic_nd P) a b lt
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
  obtain ⟨mem,jam,_⟩ := (P.traffic_spec Q).mp hk
  obtain ⟨σ,rfl⟩ := P.space_code mem
  exact ⟨σ,jam,((Q.traffic_spec P).mp n).2.1⟩

end Xinghan.Joint
