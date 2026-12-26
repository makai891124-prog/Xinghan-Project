import ReturnMap

/-!
# 哪些第五步的实现来自同一批起点

若起点块内每个选择都连续受阻，十步回返是这个有限块的置换。
在第五步的同一块内，一个指定实现有原像，当且仅当它自己的五步也受阻。
在反例假设下取遍整块，从而能同时翻转任意指定的两个自由顶点。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (Good Stuck5 back5 lanePin switchCube)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c d : V → Color} {a z : V}
  {σ τ : Bits G v x l c}

theorem Setup.half_valid (P : Setup G v x l f c) (h : P.live σ) :
    Good G v (P.half σ) ∧ Same (lanePin x l) c (P.half σ) := by
  have y := valid (pin := lanePin x l) P.proper σ
  obtain ⟨a,b⟩ := Fixed.back5_valid P.wheel P.finite y.1 (Twin.chart_of_same P.chart y.2.1) h.1
  exact ⟨a, fun i m => (b i m).trans (y.2.1 i m)⟩

theorem Setup.half_inj (P : Setup G v x l f c) (s : P.live σ) (t : P.live τ)
    (eq : P.half σ = P.half τ) : σ = τ := by
  have a := valid (pin := lanePin x l) P.proper σ
  have b := valid (pin := lanePin x l) P.proper τ
  exact encoding_inj _ _ _ (Fixed.back5_inj P.wheel P.finite a.1 (Twin.chart_of_same P.chart a.2.1)
    s.1 b.1 (Twin.chart_of_same P.chart b.2.1) t.1 eq)

theorem Setup.out_inj (P : Setup G v x l f c) (s : P.live σ) (t : P.live τ)
    (eq : P.out σ = P.out τ) : σ = τ := by
  obtain ⟨ha,sa⟩ := P.half_valid s
  obtain ⟨hb,sb⟩ := P.half_valid t
  have last := (P.out_exact s).symm.trans ((congrArg P.start eq).trans (P.out_exact t))
  exact P.half_inj s t (Fixed.back5_inj P.wheel P.finite ha (Twin.chart_of_same P.chart sa)
    s.2 hb (Twin.chart_of_same P.chart sb) t.2 last)

theorem Setup.out_onto (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ) (σ : Bits G v x l c) :
    ∃ τ, P.out τ = σ := by
  have full := Fixed.cube_total P.key_mem
  obtain ⟨t,_,eq⟩ := Twin.closed_onto (g := P.out) (Fixed.cube_nodup P.key_nd)
    (Nat.le_refl _) (fun _ _ => full _) (fun i _ j _ => P.out_inj (all i) (all j)) (full σ)
  exact ⟨t,eq⟩


theorem Setup.half_back (P : Setup G v x l f c) (h : P.live σ)
    (cell : Cell (cut G v).edge (lanePin x l) (P.half σ) d) (j : Stuck5 G v x f d) :
    Cell (cut G v).edge (lanePin x l) c (back5 G v x f d l) := by
  have y := valid (pin := lanePin x l) P.proper σ
  obtain ⟨⟨i,_,loss⟩,_⟩ := Twin.endpoint_loss P.wheel P.finite y.1
    (Twin.chart_of_same P.chart y.2.1) P.pair h.1
  have ne : mask c ≠ mask d := fun e => loss
    (congrFun (cell.2.2.symm.trans (e.symm.trans y.2.2.symm)) i)
  have sd : Same (lanePin x l) c d := fun i p =>
    (cell.2.1 i p).trans ((P.half_valid h).2 i p)
  have ch := Twin.chart_of_same P.chart sd
  obtain ⟨ok,fix⟩ := Fixed.back5_valid P.wheel P.finite cell.1 ch j
  have same : Same (lanePin x l) c (back5 G v x f d l) := fun i p => (fix i p).trans (sd i p)
  refine ⟨ok,same,?_⟩
  obtain ⟨⟨b,_,nb⟩,_⟩ := Twin.endpoint_loss P.wheel P.finite cell.1 ch P.pair j
  have other : mask (back5 G v x f d l) ≠ mask d := fun e => nb (congrFun e b)
  obtain ⟨m,n,two⟩ := P.masks
  have choice := two _ ok same
  rcases two.sides P.proper (fun _ _ => rfl) cell.1 sd ne with ⟨u,v⟩|⟨u,v⟩
  · exact (choice.resolve_right (fun g => other (g.trans v.symm))).trans u.symm
  · exact (choice.resolve_left (fun g => other (g.trans v.symm))).trans u.symm

theorem Setup.half_image (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (cell : Cell (cut G v).edge (lanePin x l) (P.half σ) d) :
    (∃ τ, P.half τ = d) ↔ Stuck5 G v x f d := by
  constructor
  · rintro ⟨τ,rfl⟩
    exact (all τ).2
  intro j
  have code := recover P.proper (P.half_back (all σ) cell j)
  obtain ⟨τ,e⟩ := P.out_onto all (extract (cut G v).edge (lanePin x l) c (back5 G v x f d l))
  have last := (P.out_exact (all τ)).symm.trans ((congrArg P.start e).trans code)
  obtain ⟨ok,sa⟩ := P.half_valid (all τ)
  have sd : Same (lanePin x l) c d := fun i p =>
    (cell.2.1 i p).trans ((P.half_valid (all σ)).2 i p)
  exact ⟨τ,Fixed.back5_inj P.wheel P.finite ok (Twin.chart_of_same P.chart sa) (all τ).2
    cell.1 (Twin.chart_of_same P.chart sd) j last⟩

theorem Setup.half_onto (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (cell : Cell (cut G v).edge (lanePin x l) (P.half σ) d) :
    ∃ τ, P.half τ = d := by
  have all : ∀ ξ, P.live ξ := fun _ => byContradiction fun no => bad (P.wins (P.exit_of_dead no))
  have sd : Same (lanePin x l) c d := fun i p =>
    (cell.2.1 i p).trans ((P.half_valid (all σ)).2 i p)
  exact (P.half_image all cell).mpr (byContradiction fun clear =>
    bad (Twin.first_witness P.wheel P.finite cell.1 (Twin.chart_of_same P.chart sd) clear).2.2)


theorem Setup.half_flip_all (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (σ : Bits G v x l c) :
    ∃ τ, ∀ a, (∃ i, tag (cut G v).edge (lanePin x l) (P.half σ) a = some i) →
      P.half τ a = change (P.half σ a) true := by
  have h : P.live σ := byContradiction fun no => bad (P.wins (P.exit_of_dead no))
  have cell := valid (pin := lanePin x l) (P.half_valid h).1 (fun _ => true)
  obtain ⟨τ,e⟩ := P.half_onto bad cell
  refine ⟨τ,?_⟩
  rintro a ⟨i,tagged⟩
  rw [e,realize,tagged]
  rfl

/-- 两点可以属于同一个自由分量，也可以属于不同分量。 -/
theorem Setup.half_swap (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (ha : P.half σ a = f B) (hz : P.half σ z = f C)
    (ta : ∃ i, tag (cut G v).edge (lanePin x l) (P.half σ) a = some i)
    (tz : ∃ i, tag (cut G v).edge (lanePin x l) (P.half σ) z = some i) :
    ∃ τ, P.half τ a = f C ∧ P.half τ z = f B := by
  obtain ⟨τ,h⟩ := P.half_flip_all bad σ
  have ne : f B ≠ f C := fun e => nomatch P.chart.separate e
  have bc : change (f B) true = f C := by
    apply Prod.ext
    · exact P.pair
    have neq : (f B).2 ≠ (f C).2 := fun e => ne (Prod.ext P.pair e)
    exact (show ∀ i j : Bool, i ≠ j → (i ^^ true) = j by decide) _ _ neq
  refine ⟨τ,?_,?_⟩
  · rw [h a ta,ha,bc]
  · rw [h z tz,hz,← bc,change_back]

end Xinghan.Joint
