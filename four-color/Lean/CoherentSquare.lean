import CoherentFour
import CoherentCollar

/-!
# 四条固定 AD 对边最多承载一个净单位

按初始分量记录每个三角面的有向对边。四边证书要求按重数重排后
恰为一条四步闭路。它不依赖哪份开关选择走满十步。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface residue)
open Xinghan.Ten (Face Edge stamp Clock Sparse Pair Avoid winding)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}
  {σ : Bits G v x l c} {i : K G v x l c} {fs : List (Face V)}

noncomputable def Setup.oppositeAt (P : Setup G v x l f c) (i : K G v x l c)
    (a b d : V) : List (Edge V) :=
  if P.owner a = some i ∧ P.owner b = none ∧ P.owner d = none then [(b,d)] else []

noncomputable def Setup.collarAt (P : Setup G v x l f c) (i : K G v x l c)
    (r : Face V) :=
  P.oppositeAt i r.1 r.2.1 r.2.2 ++ P.oppositeAt i r.2.1 r.2.2 r.1 ++
    P.oppositeAt i r.2.2 r.1 r.2.1

def Setup.square (P : Setup G v x l f c) (fs : List (Face V)) (i : K G v x l c) :=
  ∃ a b d e, (fs.flatMap (P.collarAt i)).Perm [(a,b),(b,d),(d,e),(e,a)]

theorem Setup.mem_opposite (P : Setup G v x l f c) {a b d : V}
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (m : (u,z) ∈ P.oppositeAt i a b d) : P.collar i u z := by
  unfold Setup.oppositeAt at m
  split at m
  next h =>
    have e := List.mem_singleton.mp m
    cases e
    exact P.owner_across ab bd da h.1 h.2.1 h.2.2
  next => contradiction

theorem Setup.mem_collar (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (m : (u,z) ∈ fs.flatMap (P.collarAt i)) : P.collar i u z := by
  obtain ⟨r,mr,hit⟩ := List.mem_flatMap.mp m
  obtain ⟨ab,bd,da⟩ := surface.1 r mr
  simp only [Setup.collarAt,List.mem_append] at hit
  rcases hit with (e|e)|e
  · exact P.mem_opposite ab bd da e
  · exact P.mem_opposite bd da ab e
  · exact P.mem_opposite da ab bd e

theorem Setup.sum_opposite (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (a b d : V) :
    ((P.oppositeAt i a b d).map fun e => P.weight σ e.1 e.2).sum =
      P.cornerAt σ i (fun _ _ => 0) a b d := by
  cases ha : P.owner a <;> cases hb : P.owner b <;> cases hd : P.owner d <;>
    simp [Setup.oppositeAt,Setup.cornerAt,residue,ha,hb,hd] <;> split <;> simp

theorem Setup.collar_sum (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) :
    P.net fs σ i = ((fs.flatMap (P.collarAt i)).map fun e => P.weight σ e.1 e.2).sum := by
  rw [P.net_formula h surface i (fun _ _ => 0)]
  clear surface
  induction fs with
  | nil => rfl
  | cons r fs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp only [Setup.collarAt,List.map_append,List.sum_append,P.sum_opposite,Setup.faceAt]

theorem Setup.collar_clock (P : Setup G v x l f c) (h : P.live σ) (e : P.collar i u z) :
    Clock (P.history σ u) := by
  have no : P.owner u = none := ite_eq_right e.1
  exact P.local_clock h (P.hole_empty σ no) (P.finite.2 _ _ e.2.2.1).1

theorem Setup.collar_avoid (P : Setup G v x l f c) (h : P.live σ) (e : P.collar i u z) :
    Avoid (stamp (P.history σ u)) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  have a : f (P.history σ u 0) = P.start σ u :=
    Fixed.role5_spec P.wheel s.1 ch h.1 0 (by decide) u
  have k := (P.collar_clock h e).marks 8
  have cb : (P.history σ u 0 = C ↔ stamp (P.history σ u) 8) ∧
      (P.history σ u 0 = B ↔ stamp (P.history σ u) 9) := k
  refine ⟨fun hit => e.1 ?_,fun hit => e.1 ?_⟩
  · rw [cb.1.mpr hit] at a
    exact (congrArg Prod.fst a.symm).trans P.pair.symm
  · rw [cb.2.mpr hit] at a
    exact (congrArg Prod.fst a.symm).trans rfl

theorem Setup.collar_pair (P : Setup G v x l f c) (h : P.live σ) (e : P.collar i u z) :
    Pair (stamp (P.history σ u)) (stamp (P.history σ z)) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  exact (P.collar_clock h e).pair (P.collar_clock h (P.collar_symm e))
    (Ten.tape_edge P.wheel s.1 ch h.1 hd chd h.2 e.2.2.1)

theorem Setup.four_edges (P : Setup G v x l f c) (h : P.live σ) {a b d e : V}
    (ab : P.collar i a b) (bd : P.collar i b d) (de : P.collar i d e)
    (ea : P.collar i e a) :
    P.weight σ a b + P.weight σ b d + P.weight σ d e + P.weight σ e a < 10 :=
  Ten.four_bound (P.collar_clock h ab).sparse (P.collar_clock h bd).sparse
    (P.collar_clock h de).sparse (P.collar_clock h ea).sparse
    (P.collar_pair h ab) (P.collar_pair h bd) (P.collar_pair h de) (P.collar_pair h ea)
    (P.collar_avoid h ab) (P.collar_avoid h bd) (P.collar_avoid h de) (P.collar_avoid h ea)

theorem Setup.square_abs (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (sq : P.square fs i) :
    -10 < P.net fs σ i ∧ P.net fs σ i < 10 := by
  obtain ⟨a,b,d,e,order⟩ := sq
  have path {u z} (m : (u,z) ∈ [(a,b),(b,d),(d,e),(e,a)]) : P.collar i u z :=
    P.mem_collar surface (order.mem_iff.mpr m)
  have ab := path (u := a) (z := b) (by simp)
  have bd := path (u := b) (z := d) (by simp)
  have de := path (u := d) (z := e) (by simp)
  have ea := path (u := e) (z := a) (by simp)
  have up := P.four_edges h ab bd de ea
  have low := P.four_edges h (P.collar_symm ea) (P.collar_symm de)
    (P.collar_symm bd) (P.collar_symm ab)
  rw [P.weight_skew σ a e,P.weight_skew σ e d,P.weight_skew σ d b,P.weight_skew σ b a] at low
  rw [P.collar_sum h surface,Ten.perm_sum (order.map (fun t => P.weight σ t.1 t.2))]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem Setup.square_bound (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (sq : P.square fs i) :
    P.net fs σ i < 10 := (P.square_abs h surface sq).2

theorem Setup.square_range (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (sq : P.square fs i) :
    P.net fs σ i = -5 ∨ P.net fs σ i = 0 ∨ P.net fs σ i = 5 := by
  have bound := P.square_abs h surface sq
  have units : ∃ n : Int, P.net fs σ i = 5 * n :=
    P.component_units h surface i (fun _ _ => 0)
  omega

end Xinghan.Joint
