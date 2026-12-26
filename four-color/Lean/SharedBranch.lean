import SharedFlow

/-!
# 第三次根交换的分歧来自哪个点？

换一个自由 BC 位不会移动时刻 2 的 C 集合，因为该集合就是起初的 D 集合。
因此根的 AC 分量失去一点时，沿旧侧独有的路径回溯，必有一个 A 点退出 AC。
该点还带有从源分量出发的两步空间传递证书。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin run5 paletteAt turn pos)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u : V}
  {σ τ : Bits G v x l c} {i : K G v x l c}

theorem Setup.two_c_iff (P : Setup G v x l f c) (hs : P.live σ) (u : V) :
    P.history σ u 2 = C ↔ P.start σ u = f D := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  have t0 := Ten.links (Fixed.role5_step P.wheel s.1 ch hs.1 u 0 (by decide))
  have t1 := Ten.links (Fixed.role5_step P.wheel s.1 ch hs.1 u 1 (by decide))
  have eq : P.history σ u 2 = C ↔ P.history σ u 0 = D := t1.2.trans t0.1
  have k : f (P.history σ u 0) = P.start σ u := P.history_ink hs 0 (by decide) u
  rw [eq,← k]
  exact ⟨congrArg f,fun h => P.chart.separate h⟩

theorem Setup.two_c_same (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (mi : i ∈ P.bc) (off : ∀ k, k ≠ i → σ k = τ k) (diff : σ i ≠ τ i) (u : V) :
    P.history σ u 2 = C ↔ P.history τ u 2 = C := by
  rw [P.two_c_iff hs,P.two_c_iff ht]
  by_cases eq : P.start σ u = P.start τ u
  · rw [eq]
  have mem := (P.single_source off diff u).mp eq
  have bc : mask c u = (f B).1 := by
    apply byContradiction
    intro ad
    exact (P.ad_key ad (tag_of_mem i mem)).1 mi
  have no (t : Bits G v x l c) : P.start t u ≠ f D := by
    intro h
    have mbe : (f D).1 = (f B).1 := (congrArg Prod.fst h.symm).trans bc
    rcases Fixed.two_in_one_bit (f B) (f C) (f D)
      (fun e => nomatch P.chart.separate e) P.pair mbe with q|q <;> nomatch P.chart.separate q
  exact iff_of_false (no σ) (no τ)

theorem Setup.two_ac_iff (P : Setup G v x l f c) (hs : P.live σ) (u : V) :
    Two (run5 G v x f (P.start σ) 2) (paletteAt f 2 A) (paletteAt f 2 C) u ↔
      AC (P.history σ u 2) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := hs.1.chart P.wheel s.1 (Twin.chart_of_same P.chart s.2.1) (n := 2) (by decide)
  have ink : paletteAt f 2 (P.history σ u 2) = run5 G v x f (P.start σ) 2 u :=
    P.history_ink hs 2 (by decide) u
  unfold Two
  rw [← ink]
  exact ⟨Or.imp (fun k => ch.separate k) (fun k => ch.separate k),
    Or.imp (congrArg _) (congrArg _)⟩

/-- z 既是起初第 i 位的两步影响所及，又能沿旧侧独有的根分量走到 u。 -/
theorem Setup.hit_branch (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (mi : i ∈ P.bc) (off : ∀ k, k ≠ i → σ k = τ k) (diff : σ i ≠ τ i)
    (on : P.hitTwo σ u) (miss : ¬ P.hitTwo τ u) :
    ∃ z, P.history σ z 2 = A ∧ ¬ AC (P.history τ z 2) ∧
      (∃ y, i.val y ∧ ReturnFront.Chain G v x f (P.start σ) (P.start τ) y 2 z) ∧
      ReturnFront.Branch (cut G v).edge (run5 G v x f (P.start σ) 2)
        (run5 G v x f (P.start τ) 2) (paletteAt f 2 A) (paletteAt f 2 C)
        (pos x (turn 2) Seat.p) z u := by
  obtain ⟨z,ne,br⟩ := ReturnFront.branch_of_miss on miss
  have out := mt (P.two_ac_iff ht z).mpr br.1
  have ac := (P.two_ac_iff hs z).mp (Reduction.reverse_walk br.2).ends.1.ends
  have a := ac.resolve_right (fun h => out (.inr ((P.two_c_same hs ht mi off diff z).mp h)))
  obtain ⟨y,yn,route⟩ := ReturnFront.run_source ne
  exact ⟨z,a,out,⟨y,(P.single_source off diff y).mp yn,route⟩,br⟩

theorem Setup.hit_mono (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (mi : i ∈ P.bc) (off : ∀ k, k ≠ i → σ k = τ k) (diff : σ i ≠ τ i)
    (sub : ∀ z, P.history σ z 2 = A → P.history τ z 2 = A)
    (on : P.hitTwo σ u) : P.hitTwo τ u := by
  apply byContradiction
  intro miss
  obtain ⟨z,a,out,_⟩ := P.hit_branch hs ht mi off diff on miss
  exact out (.inl (sub z a))

end Xinghan.Joint
