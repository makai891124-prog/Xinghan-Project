import TwelveChange

/-! 双倍内项可在两处交界读取。两份起点的交界子图可以不同。 -/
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

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}

noncomputable def phasePot (k : Int) : Int := -unitOf (k > 0) - unitOf (k > 5)

theorem two_jumps {m n w : Int} (hm : 0 ≤ m ∧ m ≤ 9) (hn : 0 ≤ n ∧ n ≤ 9)
    (tick : 10 * w + n - m = -1 ∨ 10 * w + n - m = 1) :
    2 * w - (phasePot n - phasePot m) =
      if gatePhase m n then unitOf (m = 0 ∨ m = 5) - unitOf (n = 0 ∨ n = 5) else 0 := by
  have up : (m = 0 ∨ m = 5) → (n = 1 ∨ n = 6) → n = m+1 := by omega
  have down : (n = 0 ∨ n = 5) → (m = 1 ∨ m = 6) → m = n+1 := by omega
  unfold phasePot unitOf gatePhase crossPhase
  split
  · grind only
  · split <;> split <;> split <;> split <;> omega

noncomputable def Setup.cutValue (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) (u y z : V) :=
  if P.innerStep fs σ i y z ∧ ¬ P.alignedAt σ u ∧
      gatePhase (P.coilLevel σ y) (P.coilLevel σ z) then
    unitOf (dimAt (stamp (P.history σ y))) - unitOf (dimAt (stamp (P.history σ z)))
  else 0

noncomputable def Setup.phaseLoss (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) (u y z : V) :=
  2 * P.inward i (P.charge σ true) u y z - P.inward i (P.fit fs σ i true (fun _ => 0)) u y z -
    P.inward i (P.fit fs σ i true (fun w => phasePot (P.coilLevel σ w))) u y z

theorem Setup.phase_loss (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (m : CyclicFace fs u y z) (out : P.owner u ≠ some i)
    (my : P.owner y = some i) (mz : P.owner z = some i) :
    P.phaseLoss fs σ i u y z = P.cutValue fs σ i u y z := by
  have edges : (cut G v).edge u y ∧ (cut G v).edge y z ∧ (cut G v).edge z u := by
    rcases m with m|m|m
    · exact surface.1 _ m
    · obtain ⟨p,q,r⟩ := surface.1 _ m; exact ⟨r,p,q⟩
    · obtain ⟨p,q,r⟩ := surface.1 _ m; exact ⟨q,r,p⟩
  unfold Setup.phaseLoss Setup.cutValue
  have hot : P.owner u ≠ some i ∧ P.owner y = some i ∧ P.owner z = some i := ⟨out,my,mz⟩
  unfold Setup.inward
  rw [ite_eq_left hot,ite_eq_left hot,ite_eq_left hot]
  unfold Setup.charge Setup.fit
  by_cases same : P.alignedAt σ u
  · simp [same]
  by_cases has : P.hasAligned fs σ i y z
  · have e : P.innerStep fs σ i y z := ⟨my,mz,has,u,same,out,.inl m⟩
    have k := two_jumps (P.level_range σ y) (P.level_range σ z) (P.inner_tick hs surface go e)
    simp only [same,has,e,ite_false,ite_true,not_false_eq_true,true_and]
    by_cases phase : gatePhase (P.coilLevel σ y) (P.coilLevel σ z)
    · obtain ⟨_,_,ry,rz⟩ :=
        (P.phase_face hs go my mz edges.1 edges.2.1 edges.2.2).1 phase
      rw [ite_eq_left phase] at k ⊢
      rw [ry.1,rz.1]
      unfold Setup.coilLevel at *
      omega
    · rw [ite_eq_right phase] at k ⊢
      omega
  · have no : ¬ P.innerStep fs σ i y z := fun e => has e.2.2.1
    simp [no,same,has]
    <;> omega


theorem Setup.loss_same (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (m : CyclicFace fs u y z) : P.phaseLoss fs σ i u y z = P.phaseLoss fs τ i u y z := by
  by_cases h : P.owner u ≠ some i ∧ P.owner y = some i ∧ P.owner z = some i
  · obtain ⟨out,my,mz⟩ := h
    rw [P.phase_loss hs surface go m out my mz,P.phase_loss ht surface go' m out my mz]
    have edges : (cut G v).edge u y ∧ (cut G v).edge y z ∧ (cut G v).edge z u := by
      rcases m with m|m|m
      · exact surface.1 _ m
      · obtain ⟨p,q,r⟩ := surface.1 _ m; exact ⟨r,p,q⟩
      · obtain ⟨p,q,r⟩ := surface.1 _ m; exact ⟨q,r,p⟩
    have test : (P.innerStep fs σ i y z ∧ ¬ P.alignedAt σ u ∧
        gatePhase (P.coilLevel σ y) (P.coilLevel σ z)) ↔
        (P.innerStep fs τ i y z ∧ ¬ P.alignedAt τ u ∧
        gatePhase (P.coilLevel τ y) (P.coilLevel τ z)) := by
      constructor
      · rintro ⟨e,a,k⟩
        obtain ⟨t,x,j⟩ := P.phase_transfer hs ht surface go go' same same' e k
        exact ⟨t,mt (j u edges.1 edges.2.2).mpr a,x⟩
      · rintro ⟨e,a,k⟩
        obtain ⟨t,x,j⟩ := P.phase_transfer ht hs surface go' go same' same e k
        exact ⟨t,mt (j u edges.1 edges.2.2).mpr a,x⟩
    obtain ⟨m₁,m₂⟩ := P.finite.2 _ _ edges.2.1
    unfold Setup.cutValue
    simp only [test,P.same_dim hs ht m₁,P.same_dim hs ht m₂]
  · unfold Setup.phaseLoss Setup.inward
    simp only [ite_eq_right h]

/-- 同一冻结背景中，只要两份起点各自十步翻向，内项连整数符号都相同。
不要求两份起点相邻，不要求逐点翻动后的起点受阻。 -/
theorem Setup.inner_rigid (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) :
    P.innerSum fs σ i true = P.innerSum fs τ i true := by
  let H (t : List (Ten.Face V)) (g : V → V → V → Int) := (t.map (P.faceLoss i g)).sum
  let total (r : Bits G v x l c) (t : List (Ten.Face V)) :=
    2 * H t (P.charge r true) - H t (P.fit fs r i true (fun _ => 0)) -
      H t (P.fit fs r i true (fun w => phasePot (P.coilLevel r w)))
  have result (t : List (Ten.Face V)) (sub : t ⊆ fs) : total σ t = total τ t := by
    induction t with
    | nil => rfl
    | cons t l ih =>
      obtain ⟨a,b,d⟩ := t
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have m := sub List.mem_cons_self
      have ab := P.loss_same hs ht surface go go' same same' (u := a) (y := b) (z := d) (.inl m)
      have bd := P.loss_same hs ht surface go go' same same' (u := b) (y := d) (z := a) (.inr (.inr m))
      have da := P.loss_same hs ht surface go go' same same' (u := d) (y := a) (z := b) (.inr (.inl m))
      unfold Setup.phaseLoss at ab bd da
      simp only [total,H,List.map_cons,List.sum_cons,Setup.faceLoss] at tail ⊢
      omega
  have eq := result fs (fun _ h => h)
  simp only [total,H,P.fit_zero hs surface,P.fit_zero ht surface] at eq
  unfold Setup.innerSum
  omega

end Xinghan.Joint
