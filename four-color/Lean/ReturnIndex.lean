import ReturnCharge

/-!
# 每一份走满十步的轨迹留下两个单位的净绕数

把时间中心选在任意连续五个剩余类代表上。对边缺口只可能是 0、5、−5。
选代表的切口可以按翻转分量任意改变。至少有一个固定分量在所有切口下
都有正的净贡献。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Ten (height stamp winding)
open Xinghan.TenLocal (norm)
open Xinghan.Flux (charge Surface)
open Xinghan.Sieve (count)

theorem quantized (U V : Ten.Stamp) (k : Int) :
    let r := winding U V - (norm (height V - k) - norm (height U - k))
    r = 5 ∨ r = 0 ∨ r = -5 := by
  unfold winding TenLocal.weight
  split
  · unfold norm at *
    omega
  · split <;> unfold norm at * <;> omega

noncomputable def Setup.cutHeight (P : Setup G v x l f c) (σ : Bits G v x l c)
    (k : K G v x l c → Int) (i : K G v x l c) (a : V) :=
  norm (height (stamp (P.history σ a)) - k i)

noncomputable def Setup.localSum (P : Setup G v x l f c) (σ : Bits G v x l c)
    (k : K G v x l c → Int) :=
  charge (P.hole σ) (P.weight σ) (P.cutHeight σ k)

theorem Setup.local_values (P : Setup G v x l f c) (σ : Bits G v x l c)
    (k : K G v x l c → Int) (r : Ten.Face V) :
    P.localSum σ k r = 5 ∨ P.localSum σ k r = 0 ∨ P.localSum σ k r = -5 := by
  rcases r with ⟨a,b,d⟩
  have atEdge (b d : V) (i : K G v x l c) :=
    quantized (stamp (P.history σ b)) (stamp (P.history σ d)) (k i)
  cases ha : P.hole σ a <;> cases hb : P.hole σ b <;> cases hd : P.hole σ d <;>
    simp [Setup.localSum,charge,Flux.residue,ha,hb,hd]
  · exact atEdge a b _
  · exact atEdge d a _
  · exact atEdge b d _

theorem net_units {X : Type} (xs : List X) (g : X → Int)
    (range : ∀ x, g x = 5 ∨ g x = 0 ∨ g x = -5) :
    (xs.map g).sum = 5 * (count xs (fun x => g x = 5) : Int) -
      5 * (count xs (fun x => g x = -5) : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    rcases range x with a|a|a <;> simp [count,Sieve.restrictTo,a] <;> omega

theorem Setup.two_units (P : Setup G v x l f c) (h : P.live σ)
    {fs : List (Ten.Face V)} (surface : Surface (cut G v).edge x fs)
    (k : K G v x l c → Int) :
    count fs (fun r => P.localSum σ k r = 5) =
    count fs (fun r => P.localSum σ k r = -5) + 2 := by
  have ten : (fs.map (P.localSum σ k)).sum = 10 := P.balance h surface (P.cutHeight σ k)
  rw [net_units fs _ (P.local_values σ k)] at ten
  omega


/-- 一个非零面的归属。多孔或无孔的面始终贡献零。 -/
noncomputable def Setup.sourceKey (P : Setup G v x l f c) (σ : Bits G v x l c)
    (r : Ten.Face V) :=
  match P.hole σ r.1, P.hole σ r.2.1, P.hole σ r.2.2 with
  | some i, none, none => some i
  | none, some i, none => some i
  | none, none, some i => some i
  | _, _, _ => none

theorem Setup.source_flip (P : Setup G v x l f c) (σ : Bits G v x l c) (r : Ten.Face V)
    (src : P.sourceKey σ r = some i) : i ∈ P.bc ∧ P.out σ i ≠ σ i := by
  have go (u) (m : P.hole σ u = some i) : i ∈ P.bc ∧ P.out σ i ≠ σ i :=
    ⟨P.bc_iff.mpr ⟨u,(P.hole_iff.mp m).1⟩,(P.hole_iff.mp m).2⟩
  unfold Setup.sourceKey at src
  split at src
  · cases src; exact go _ (by assumption)
  · cases src; exact go _ (by assumption)
  · cases src; exact go _ (by assumption)
  · contradiction

theorem Setup.depends (P : Setup G v x l f c) (σ : Bits G v x l c) (r : Ten.Face V)
    (φ ψ : K G v x l c → V → Int)
    (eq : ∀ j, P.sourceKey σ r = some j → φ j = ψ j) :
    charge (P.hole σ) (P.weight σ) φ r = charge (P.hole σ) (P.weight σ) ψ r := by
  rcases r with ⟨a,b,d⟩
  cases ha : P.hole σ a <;> cases hb : P.hole σ b <;> cases hd : P.hole σ d <;>
    simp [Setup.sourceKey,charge,Flux.residue,ha,hb,hd] at eq ⊢ <;> rw [eq]

noncomputable def Setup.portion (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (φ : K G v x l c → V → Int) (r : Ten.Face V) :=
  if P.sourceKey σ r = some i then charge (P.hole σ) (P.weight σ) φ r else 0

theorem Setup.invariant (P : Setup G v x l f c) (h : P.live σ)
    {fs : List (Ten.Face V)} (surface : Surface (cut G v).edge x fs)
    (i : K G v x l c) (φ ψ : K G v x l c → V → Int) :
    (fs.map (P.portion σ i φ)).sum = (fs.map (P.portion σ i ψ)).sum := by
  let blend := fun j => if j = i then ψ j else φ j
  let W := P.weight σ
  let A := P.hole σ
  have eq : fs.map (fun r => charge A W blend r + P.portion σ i φ r) =
      fs.map (fun r => charge A W φ r + P.portion σ i ψ r) := by
    apply List.map_congr_left
    intro r _
    by_cases e : P.sourceKey σ r = some i
    · have same := P.depends σ r blend ψ (fun j h => by
        have ji := Option.some.inj (h.symm.trans e)
        simp [blend,ji])
      simp [A,W,Setup.portion,e,same,Int.add_comm]
    · have same := P.depends σ r blend φ (fun j h => by
        have ji : j ≠ i := fun g => e (g ▸ h)
        simp [blend,ji])
      simp [A,W,Setup.portion,e,same]
  have sum := congrArg List.sum eq
  rw [SignCube.sum_add fs (charge A W blend) (P.portion σ i φ),
    SignCube.sum_add fs (charge A W φ) (P.portion σ i ψ),
    P.balance h surface blend,P.balance h surface φ] at sum
  omega



theorem Setup.source_zero (P : Setup G v x l f c) (σ : Bits G v x l c)
    (r : Ten.Face V) (φ : K G v x l c → V → Int) (none : P.sourceKey σ r = Option.none) :
    charge (P.hole σ) (P.weight σ) φ r = 0 := by
  rcases r with ⟨a,b,d⟩
  cases ha : P.hole σ a <;> cases hb : P.hole σ b <;> cases hd : P.hole σ d <;>
    simp [Setup.sourceKey,charge,Flux.residue,ha,hb,hd] at none ⊢

theorem single_sum {X : Type} [DecidableEq X] (L : List X) (nd : L.Nodup) {j : X}
    (m : j ∈ L) (z : Int) :
    (L.map (fun i => if j = i then z else 0)).sum = z := by
  induction L with
  | nil => contradiction
  | cons i L ih =>
    obtain ⟨miss,uniq⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left (rfl : i = i),SignCube.sum_zero (xs := L) (f := fun j => if i = j then z else 0)
        (fun j mj => ite_eq_right (fun eq : i = j => miss (eq.symm ▸ mj)))]
      omega
    simp [e,ih uniq ((List.mem_cons.mp m).resolve_left e)]

theorem Setup.partition_ten (P : Setup G v x l f c) (h : P.live σ)
    {fs : List (Ten.Face V)} (surface : Surface (cut G v).edge x fs)
    (φ : K G v x l c → V → Int) :
    (P.bc.map fun i => (fs.map (P.portion σ i φ)).sum).sum = 10 := by
  rw [SignCube.sum_swap P.bc fs (fun i => P.portion σ i φ),← P.balance h surface φ]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  cases e : P.sourceKey σ r with
  | none =>
    rw [P.source_zero σ r φ e]
    exact SignCube.sum_zero (fun i _ => by simp [Setup.portion,e])
  | some i =>
    simp only [Setup.portion,e,Option.some.injEq]
    exact single_sum _ P.bc_nd (P.source_flip σ r e).1 _

theorem Setup.positive_key (P : Setup G v x l f c) (h : P.live σ)
    {fs : List (Ten.Face V)} (surface : Surface (cut G v).edge x fs) :
    ∃ i ∈ P.bc, P.out σ i ≠ σ i ∧ ∀ φ, 0 < (fs.map (P.portion σ i φ)).sum := by
  let φ : K G v x l c → V → Int := fun _ _ => 0
  have get (L : List (K G v x l c)) (positive :
      0 < (L.map fun i => (fs.map (P.portion σ i φ)).sum).sum) :
      ∃ i ∈ L, 0 < (fs.map (P.portion σ i φ)).sum := by
    induction L with
    | nil => contradiction
    | cons i L ih =>
      rw [List.map_cons,List.sum_cons] at positive
      by_cases pos : 0 < (fs.map (P.portion σ i φ)).sum
      · exact ⟨i,List.mem_cons_self,pos⟩
      obtain ⟨j,m,k⟩ := ih (by omega)
      exact ⟨j,List.mem_cons_of_mem i m,k⟩
  obtain ⟨i,m,k⟩ := get P.bc (by rw [P.partition_ten h surface]; decide)
  refine ⟨i,m,?_,fun ψ => by rwa [P.invariant h surface i ψ φ]⟩
  intro eq
  have no (r) : P.sourceKey σ r ≠ some i := fun e => (P.source_flip σ r e).2 eq
  have zero : (fs.map (P.portion σ i φ)).sum = 0 :=
    SignCube.sum_zero (fun r _ => by simp [Setup.portion,no r])
  omega



theorem Setup.component_units (P : Setup G v x l f c) (h : P.live σ)
    {fs : List (Ten.Face V)} (surface : Surface (cut G v).edge x fs)
    (i : K G v x l c) (φ : K G v x l c → V → Int) :
    ∃ n : Int, (fs.map (P.portion σ i φ)).sum = 5 * n := by
  let k := fun _ : K G v x l c => (0 : Int)
  let g := P.portion σ i (P.cutHeight σ k)
  have val (r) : g r = 5 ∨ g r = 0 ∨ g r = -5 := by
    unfold g Setup.portion
    split
    · exact P.local_values σ k r
    · exact Or.inr (Or.inl rfl)
  refine ⟨(count fs (fun r => g r = 5) : Int) - (count fs (fun r => g r = -5) : Int),?_⟩
  rw [P.invariant h surface i φ (P.cutHeight σ k),Int.mul_sub]
  exact net_units fs g val


end Xinghan.Joint
