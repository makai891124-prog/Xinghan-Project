import ElevenResidual

/-!
# 同一个圈点连接前后层

若每个第 k 层的点只在一侧折返，可把这个点划给它所有邻点所在的一侧。
这时绕数成为势差，闭路上的总和为零。反过来，非零闭路在指定层上
至少有一点同时连接前后两层。这里不要求闭路总是朝同一方向走。
-/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Link Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b y z u w : V}
  {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

def Setup.seamTouch (P : Setup G v x l f c) (fs : List (Ten.Face V)) (σ : Bits G v x l c)
    (i : K G v x l c) (es : List (V × V)) (y : V) (k : Int) :=
  ∃ z, ((y,z) ∈ es ∨ (z,y) ∈ es) ∧ P.innerStep fs σ i y z ∧ P.coilLevel σ z = k

theorem Setup.through_level (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    {es : List (V × V)} (loop : Travel (P.innerStep fs σ i) a a es)
    (nz : lineSum (P.debt σ true) es ≠ 0) (k : Int) (lo : 1 ≤ k) (hi : k ≤ 8) :
    ∃ y, P.coilLevel σ y = k ∧ P.seamTouch fs σ i es y (k - 1) ∧
      P.seamTouch fs σ i es y (k + 1) := by
  apply byContradiction
  intro no
  let U (y : V) := k < P.coilLevel σ y ∨
    (P.coilLevel σ y = k ∧ P.seamTouch fs σ i es y (k + 1))
  let ψ (y : V) := unitOf (U y)
  have signal {y z} (m : (y,z) ∈ es ∨ (z,y) ∈ es) (e : P.innerStep fs σ i y z) :
      (P.coilLevel σ y = k → P.coilLevel σ z = k + 1 → U y) ∧
      (P.coilLevel σ y = k → P.coilLevel σ z = k - 1 → ¬ U y) := by
    refine ⟨fun h g => .inr ⟨h,z,m,e,g⟩,?_⟩
    intro h g u
    exact no ⟨y,h,⟨z,m,e,g⟩,(u.resolve_left (by omega)).2⟩
  have diff {y z} (m : (y,z) ∈ es) (e : P.innerStep fs σ i y z) :
      P.debt σ true y z = ψ y - ψ z := by
    have side {v : V} : (k < P.coilLevel σ v → U v) ∧ (U v → k ≤ P.coilLevel σ v) :=
      ⟨Or.inl,fun p => p.elim Int.le_of_lt (fun h => Int.le_of_eq h.1.symm)⟩
    have ⟨ym,yn⟩ := @side y
    have ⟨zm,zn⟩ := @side z
    have ⟨yp,yq⟩ := signal (.inl m) e
    have ⟨zp,zq⟩ := signal (.inr m) (P.step_back e)
    have := P.inner_tick hs surface go e
    have := P.level_range σ y
    have := P.level_range σ z
    unfold ψ unitOf
    split
    next uy =>
      have ly := yn uy
      split
      · omega
      next uz =>
        have hz := mt zm uz
        have ky : P.coilLevel σ y = k → P.coilLevel σ z ≠ k - 1 := fun hy g => yq hy g uy
        have kz : P.coilLevel σ z = k → P.coilLevel σ y ≠ k + 1 := fun h g => uz (zp h g)
        omega
    next uy =>
      have hy := mt ym uy
      split
      next uz =>
        have lz := zn uz
        have ky : P.coilLevel σ y = k → P.coilLevel σ z ≠ k + 1 := fun h g => uy (yp h g)
        have kz : P.coilLevel σ z = k → P.coilLevel σ y ≠ k - 1 := fun hz g => zq hz g uz
        omega
      · omega
  have total {l : List (V × V)} {u v} (t : Travel (P.innerStep fs σ i) u v l)
      (sub : l ⊆ es) : lineSum (P.debt σ true) l = ψ u - ψ v := by
    induction t with
    | here => simp [lineSum]
    | next e _ ih =>
      have eq := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [line_cons,diff (sub List.mem_cons_self) e,eq]
      omega
  exact nz ((total loop (fun _ m => m)).trans (Int.sub_self _))

end Xinghan.Joint
