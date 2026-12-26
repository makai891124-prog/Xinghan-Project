import SixField

/-!
# 同侧的对边表无长度限制

同一顶点在时刻 0 读到 D 当且仅当在时刻 7 读到 D。
在这样的对边上，整数势差以外的部分等于内边上共同的传递差。
无论根路径在多少处进出，按全部面的重数求和都给出零。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

def Setup.synced (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  ∀ a b, (a,b) ∈ fs.flatMap (P.collarAt i) →
    (stamp (P.history σ a) 0 ↔ stamp (P.history σ a) 7)

theorem Setup.coincide (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (eq : stamp (P.history σ a) 0 ↔ stamp (P.history σ a) 7) :
    (stamp (P.history σ a) 0 ∧ stamp (P.history σ a) 7) ∨
    (stamp (P.history σ b) 0 ∧ stamp (P.history σ b) 7) := by
  by_cases h : stamp (P.history σ a) 0
  · exact .inl ⟨h,eq.mp h⟩
  have uv := P.collar_pair hs ab
  have au := P.collar_avoid hs ab
  have av := P.collar_avoid hs (P.collar_symm ab)
  exact .inr ⟨(Ten.zero_edge uv au av).resolve_left h,
    (Ten.seven_edge uv au av).resolve_left (mt eq.mpr h)⟩

theorem Setup.synced_closed (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (same : P.synced fs σ i) :
    lineSum (P.syncDet σ) (fs.flatMap (P.collarAt i)) = 0 := by
  refine P.transfer_sum surface i (P.bridgeField σ i) (P.syncDet σ)
    (P.bridge_skew σ i) (by intro a b r s; simp [Setup.bridgeField,r,s]) ?_
    (fun _ _ _ => P.bridge_two hs go)
  intro y a b face ya ab by' own oa ob
  have mem := P.link_edge surface face own oa ob
  have e := P.mem_collar surface mem
  simp only [Setup.bridgeField,oa,ob,own,ite_false,ite_true]
  rcases P.coincide hs e (same a b mem) with p|p
  · exact P.bridge_pass hs go e ya by' own p.1 p.2
  · have eq := P.bridge_pass hs go (P.collar_symm e) ((cut G v).symm by')
      ((cut G v).symm ya) own p.1 p.2
    unfold Setup.syncDet at *
    omega

theorem line_five (L : List (Ten.Edge V)) (W : V → V → Int) :
    lineSum (fun u z => 5 * W u z) L = 5 * lineSum W L := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    rw [line_cons,line_cons,ih]
    omega

theorem Setup.synced_zero (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (same : P.synced fs σ i) :
    P.net fs σ i = 0 := by
  by_cases eq : P.out σ i = σ i
  · exact P.net_zero fs eq
  let ψ := P.syncPot σ
  let L := fs.flatMap (P.collarAt i)
  have ident : lineSum (fun u z => P.weight σ u z - (ψ z - ψ u)) L =
      lineSum (fun u z => 5 * P.syncDet σ u z) L := by
    unfold lineSum
    congr 1
    apply List.map_congr_left
    rintro ⟨a,b⟩ m
    have edge := P.mem_collar surface m
    change P.weight σ a b - (P.syncPot σ b - P.syncPot σ a) = 5 * P.syncDet σ a b
    unfold Setup.syncDet
    rcases P.coincide hs edge (same a b m) with p|p
    · rw [P.sync_weight hs edge p.1 p.2]
      omega
    · rw [P.weight_skew σ a b,P.sync_weight hs (P.collar_symm edge) p.1 p.2]
      omega
  rw [line_difference,line_five,P.synced_closed hs surface eq same,
    P.collar_gradient hs surface i ψ] at ident
  have net : P.net fs σ i = lineSum (P.weight σ) L := P.collar_sum hs surface i
  omega

theorem Setup.six_synced (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring6 fs i a b d e g h)
    (a₀ : stamp (P.history σ a) 0) (a₇ : stamp (P.history σ a) 7) :
    P.synced fs σ i := by
  obtain ⟨ab,bd,de,eg,gh,ha⟩ := P.ring6_edges surface R
  obtain ⟨d₀,d₇⟩ := P.sync_next hs ab bd a₀ a₇
  obtain ⟨g₀,g₇⟩ := P.sync_next hs de eg d₀ d₇
  have step {u z} (edge : P.collar i u z)
      (p : stamp (P.history σ u) 0) (q : stamp (P.history σ u) 7) :
      stamp (P.history σ z) 0 ↔ stamp (P.history σ z) 7 :=
    iff_of_false ((P.collar_pair hs edge).1 0 p) ((P.collar_pair hs edge).1 7 q)
  intro r t m
  have rm := R.mem_iff.mp m
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at rm
  rcases rm with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact iff_of_true a₀ a₇
  · exact step ab a₀ a₇
  · exact iff_of_true d₀ d₇
  · exact step de d₀ d₇
  · exact iff_of_true g₀ g₇
  · exact step gh g₀ g₇

end Xinghan.Joint
