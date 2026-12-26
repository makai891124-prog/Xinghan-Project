import ReturnMap
import ReturnWalsh

/-!
# 两轮见证与末态符号的直接拉回

对当前图取封闭分量和联合阻挡的见证。在两轮之间逐点还原色名。
在每个选中的末态分量取一个代表，只对这些位递推正负号。
整张表无需先知道哪些初态能通过检验，也无需以全部初态为索引建立真值表。
此构造依然可能产生指数多项。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (back5 lanePin switchCube run5)
open Xinghan.Twin (K)
open Xinghan.SignCube (character response)
open Xinghan.ReturnWalsh (corr)
open Xinghan.Sieve (hit)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color}

noncomputable def alignedBox (l : List V) (f : Ink → Color) (D : Box V) : Box V :=
  fun u a => D u (if u ∈ l then f (Fixed.readRole (Fixed.paletteAt f 5) a) else a)

noncomputable def Setup.lap (_ : Setup G v x l f c) (T : List (Box V)) :=
  both (Twin.through G v x l f 5)
    (Twin.rewind G v x l f 5 (T.map (alignedBox l f)))

theorem Setup.align_fits (P : Setup G v x l f c) (d : V → Color) (D : Box V) :
    Fits (alignedBox l f D) (run5 G v x f d 5) ↔ Fits D (back5 G v x f d l) := by
  unfold Fits
  apply forall_congr'
  intro u
  by_cases m : u ∈ l
  · simp [alignedBox,back5,Fixed.runRole,m]
  · simp [alignedBox,back5,m,Fixed.run5_off P.wheel P.finite m]

theorem Setup.lap_iff (P : Setup G v x l f c) (d : V → Color) (T : List (Box V)) :
    hit (P.lap T) Fits d ↔
      Fixed.Stuck5 G v x f d ∧ hit T Fits (back5 G v x f d l) := by
  rw [Setup.lap,meet_iff,Twin.through_iff P.finite,Twin.rewind_iff P.finite]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨E,m,h⟩
    obtain ⟨D,k,rfl⟩ := List.mem_map.mp m
    exact ⟨D,k,(P.align_fits d D).mp h⟩
  · rintro ⟨D,m,h⟩
    exact ⟨_,List.mem_map.mpr ⟨D,m,rfl⟩,(P.align_fits d D).mpr h⟩

noncomputable def markBit (i : K G v x l c) (a : Bool) : Box V :=
  fun u k => u = choose i.property → ((c u).2 ^^ k.2) = a

theorem mark_iff (i : K G v x l c) (a : Bool) (d : V → Color) :
    hit [markBit i a] Fits d ↔ extract (cut G v).edge (lanePin x l) c d i = a := by
  simp only [hit,List.mem_singleton,exists_eq_left]
  constructor
  · exact fun fits => fits _ rfl
  · intro h u e
    subst u
    exact h

theorem or_hit (T U : List (Box V)) (d : V → Color) :
    hit (T ++ U) Fits d ↔ hit T Fits d ∨ hit U Fits d := by
  simp [hit,or_and_right,exists_or]

noncomputable def signs (t : Bits G v x l c) : List (K G v x l c) → Int → List (Box V)
  | [],z => if z = 1 then [fun _ _ => True] else []
  | i :: L,z =>
    if t i then both [markBit i false] (signs t L z) ++
      both [markBit i true] (signs t L (-z))
    else signs t L z

theorem signs_iff (t : Bits G v x l c) (L : List (K G v x l c)) (z : Int) (d : V → Color) :
    hit (signs t L z) Fits d ↔
      character L t (extract (cut G v).edge (lanePin x l) c d) = z := by
  induction L generalizing z with
  | nil =>
    by_cases h : z = 1 <;> simp [signs,h,hit,Fits,character,eq_comm]
  | cons i L ih =>
    let a := extract (cut G v).edge (lanePin x l) c d
    change hit (signs t (i :: L) z) Fits d ↔
      SignCube.sigma (t i) (a i) * character L t a = z
    cases e : t i with
    | false => simp [signs,e,SignCube.sigma,ih,a]
    | true =>
      rw [signs,ite_eq_left e,or_hit,meet_iff,meet_iff,mark_iff,mark_iff,ih,ih]
      cases h : a i <;> simp [a] at h <;> simp [h,SignCube.sigma,a] <;> omega


noncomputable def Setup.signEventsOn (P : Setup G v x l f c) (L : List (K G v x l c))
    (t : Bits G v x l c) (z : Int) :=
  compile (cut G v).edge (lanePin x l) c (P.lap (P.lap (signs t L z)))

noncomputable def Setup.signEvents (P : Setup G v x l f c)
    (t : Bits G v x l c) (z : Int) := P.signEventsOn P.bc t z

theorem Setup.hit_sign (P : Setup G v x l f c) (L : List (K G v x l c))
    (t : Bits G v x l c) (z : Int) (σ : Bits G v x l c) :
    hit (P.signEventsOn L t z) Clauses.Fires σ ↔
      P.live σ ∧ character L t (P.out σ) = z := by
  rw [Setup.signEventsOn,hits_iff,P.lap_iff,P.lap_iff,signs_iff,← and_assoc]
  rfl

/-- 事件表记录命中；response 对应的是避开。两个补集的差须反序。 -/
theorem Setup.pull_corr_sub (P : Setup G v x l f c) {L : List (K G v x l c)}
    (sub : L.Sublist P.keys) {t : Bits G v x l c} (ht : t ∈ switchCube L) :
    corr L (switchCube P.keys) P.live id P.out t =
      response P.keys t (P.signEventsOn L t (-1)) -
        response P.keys t (P.signEventsOn L t 1) := by
  rw [corr,ReturnWalsh.sum_guard,SignCube.response_eq P.key_nd P.key_mem,
    SignCube.response_eq P.key_nd P.key_mem]
  unfold SignCube.walsh SignCube.total
  rw [ReturnWalsh.sum_diff]
  apply congrArg List.sum
  apply List.map_congr_left
  intro σ _
  rw [ReturnWalsh.sub_character P.key_nd sub t (fun _ _ h => Fixed.cube_off ht h) σ]
  rcases SignCube.character_sign L t (P.out σ) with h|h <;>
    by_cases live : P.live σ <;>
      simp [id,SignCube.indicator,Clauses.avoids_iff,P.hit_sign,h,live]

theorem Setup.pull_corr (P : Setup G v x l f c) {t : Bits G v x l c}
    (ht : t ∈ switchCube P.bc) :
    corr P.bc (switchCube P.keys) P.live id P.out t =
      response P.keys t (P.signEvents t (-1)) - response P.keys t (P.signEvents t 1) :=
  P.pull_corr_sub (L := P.bc) List.filter_sublist ht

theorem Setup.pull_diagonal (P : Setup G v x l f c) {L : List (K G v x l c)}
    (sub : L.Sublist P.keys) :
    SignCube.total L (fun t => response P.keys t (P.signEventsOn L t (-1)) -
      response P.keys t (P.signEventsOn L t 1)) =
    (2 : Int)^L.length *
      (Sieve.count (switchCube P.keys) (fun σ => P.live σ ∧ ∀ i ∈ L, σ i = P.out σ i) : Int) := by
  refine Eq.trans ?_ (ReturnWalsh.diagonal (P.key_nd.sublist sub) (switchCube P.keys)
    P.live id P.out)
  exact SignCube.total_congr fun _ m => (P.pull_corr_sub sub m).symm

end Xinghan.Joint
