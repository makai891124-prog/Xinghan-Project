import TenLevel

/-!
# 异侧外点所对的内边形成闭合的有向和

给任意顶点整数势，在所有这类内边上求势差，结果为零。
重叠的三角面按原重数处理。偶性版本允许势差修正一个偶数。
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

theorem Setup.debt_skew (P : Setup G v x l f c) (σ : Bits G v x l c) (p : Bool) (y z : V) :
    P.debt σ p y z = -P.debt σ p z y := by
  unfold Setup.debt
  dsimp only
  omega

def Setup.hasAligned (P : Setup G v x l f c) (fs : List (Ten.Face V)) (σ : Bits G v x l c)
    (i : K G v x l c) (y z : V) :=
  ∃ u, P.alignedAt σ u ∧ P.owner u ≠ some i ∧
    (CyclicFace fs u y z ∨ CyclicFace fs u z y)

theorem Setup.hasAligned_back (P : Setup G v x l f c) (h : P.hasAligned fs σ i y z) :
    P.hasAligned fs σ i z y := by
  obtain ⟨u,a,m,h⟩ := h
  exact ⟨u,a,m,h.symm⟩

/-- 同一条边两类面都须出现。无需假设每侧恰好有一张面。 -/
def Setup.innerStep (P : Setup G v x l f c) (fs : List (Ten.Face V)) (σ : Bits G v x l c)
    (i : K G v x l c) (y z : V) :=
  P.owner y = some i ∧ P.owner z = some i ∧
    P.hasAligned fs σ i y z ∧
    ∃ u, ¬ P.alignedAt σ u ∧ P.owner u ≠ some i ∧
      (CyclicFace fs u y z ∨ CyclicFace fs u z y)

theorem Setup.step_back (P : Setup G v x l f c) (e : P.innerStep fs σ i y z) :
    P.innerStep fs σ i z y := by
  obtain ⟨a,b,c,u,d,m,h⟩ := e
  exact ⟨b,a,P.hasAligned_back c,u,d,m,h.symm⟩

noncomputable def Setup.tilt (P : Setup G v x l f c) (σ : Bits G v x l c) (ψ : V → Int)
    (u y z : V) := if P.alignedAt σ u then 0 else ψ z - ψ y

theorem Setup.inner_gradient (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) (ψ : V → Int) :
    (fs.map (P.faceLoss i (P.tilt σ ψ))).sum = 0 := by
  let side := fun u y => if P.owner u ≠ some i ∧ P.owner y = some i ∧ ¬ P.alignedAt σ u
    then 10 * ψ y else 0
  let R := fun a b => side b a - side a b
  have h := P.transfer_loss surface i R (fun _ _ => 0) (P.tilt σ ψ)
    (fun a b => by unfold R; omega) (by intro a b m n; simp [R,side,m,n])
    (by
      intro y a b face _ _ _ my oa ob
      have e := P.mem_collar surface (P.link_edge surface face my oa ob)
      have move {u z} (uz : P.collar i u z) : P.alignedAt σ u → P.alignedAt σ z :=
        ad_sync_edge (P.collar_pair hs uz) (P.collar_avoid hs uz)
          (P.collar_avoid hs (P.collar_symm uz))
      have same : P.alignedAt σ a ↔ P.alignedAt σ b := ⟨move e,move (P.collar_symm e)⟩
      simp [R,side,my,oa,ob,same])
    (by
      intro u y z _ _ _ _ out my mz
      by_cases p : P.alignedAt σ u <;> simp [R,side,out,my,mz,Setup.tilt,p] <;> omega)
  have off : lineSum (fun _ _ : V => 0) (fs.flatMap (P.collarAt i)) = 0 :=
    SignCube.sum_zero fun _ _ => rfl
  rw [off] at h
  omega

/-- 没有同侧面的内边上保留实际余项，依然严格积分为零。 -/
noncomputable def Setup.fit (P : Setup G v x l f c) (fs : List (Ten.Face V)) (σ : Bits G v x l c)
    (i : K G v x l c) (p : Bool) (ψ : V → Int) (u y z : V) :=
  if P.alignedAt σ u then 0 else
    if P.hasAligned fs σ i y z then ψ z - ψ y else P.debt σ p y z

theorem Setup.fit_zero (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) (p : Bool) (ψ : V → Int) :
    (fs.map (P.faceLoss i (P.fit fs σ i p ψ))).sum = 0 := by
  let side := fun u y => if P.owner u ≠ some i ∧ P.owner y = some i ∧ ¬ P.alignedAt σ u
    then 10 * ψ y else 0
  let core := fun a b => if P.owner a = some i ∧ P.owner b = some i ∧ ¬ P.hasAligned fs σ i a b
    then 10 * (P.debt σ p a b - (ψ b - ψ a)) else 0
  let R := fun a b => side b a - side a b + core a b
  have h := P.transfer_loss surface i R (fun _ _ => 0) (P.fit fs σ i p ψ)
    (fun a b => by
      have flip : P.hasAligned fs σ i a b ↔ P.hasAligned fs σ i b a :=
        ⟨P.hasAligned_back,P.hasAligned_back⟩
      have := P.debt_skew σ p a b
      unfold R core
      rw [flip]
      split <;> split <;> first | omega | grind only) (by intro a b m n; simp [R,side,core,m,n])
    (by
      intro y a b face _ _ _ my oa ob
      have e := P.mem_collar surface (P.link_edge surface face my oa ob)
      have move {u z} (uz : P.collar i u z) : P.alignedAt σ u → P.alignedAt σ z :=
        ad_sync_edge (P.collar_pair hs uz) (P.collar_avoid hs uz)
          (P.collar_avoid hs (P.collar_symm uz))
      have same : P.alignedAt σ a ↔ P.alignedAt σ b := ⟨move e,move (P.collar_symm e)⟩
      simp [R,side,core,my,oa,ob,same])
    (by
      intro u y z face _ _ _ out my mz
      by_cases on' : P.alignedAt σ u
      · have e : P.hasAligned fs σ i y z := ⟨u,on',out,.inl face⟩
        simp [R,side,core,out,my,mz,Setup.fit,on',e]
      by_cases e : P.hasAligned fs σ i y z <;>
        simp [R,side,core,out,my,mz,Setup.fit,on',e] <;> omega)
  have off : lineSum (fun _ _ : V => 0) (fs.flatMap (P.collarAt i)) = 0 :=
    SignCube.sum_zero fun _ _ => rfl
  rw [off] at h
  omega

theorem Setup.inner_mod (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (p : Bool) (ψ : V → Int)
    (good : ∀ y z, P.innerStep fs σ i y z → 2 ∣ P.debt σ p y z - (ψ z - ψ y)) :
    2 ∣ P.innerSum fs σ i p := by
  have one (u y z : V) (m : CyclicFace fs u y z) :
      2 ∣ P.inward i (P.charge σ p) u y z - P.inward i (P.fit fs σ i p ψ) u y z := by
    unfold Setup.inward
    split
    next h =>
      unfold Setup.charge Setup.fit
      split
      · omega
      next k =>
        split
        next w => exact good y z ⟨h.2.1,h.2.2,w,u,k,h.1,.inl m⟩
        next => omega
    next => omega
  have total (l : List (Ten.Face V)) (sub : l ⊆ fs) :
      2 ∣ (l.map (P.faceLoss i (P.charge σ p))).sum -
        (l.map (P.faceLoss i (P.fit fs σ i p ψ))).sum := by
    induction l with
    | nil => exact Int.dvd_zero _
    | cons t l ih =>
      obtain ⟨a,b,d⟩ := t
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have m := sub List.mem_cons_self
      have ab := one a b d (.inl m)
      have bd := one b d a (.inr (.inr m))
      have da := one d a b (.inr (.inl m))
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Setup.faceLoss,Setup.faceLoss]
      dsimp only
      omega
  have h := total fs (fun _ m => m)
  rw [P.fit_zero hs surface,Int.sub_zero] at h
  exact h

end Xinghan.Joint
