import TwelveOuterStep

/-! 沿实际有向三角面求和。与 SixTransport 的整除版相同，每一面保留单侧不等式。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid Face Edge)
open Xinghan.ReturnOrder (Frozen)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u z w y : V}
  {P : Setup G v x l f c} {σ τ ρ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (sides border)

theorem Setup.charge_le (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (i : K G v x l c) (R Q : V → V → Int)
    (skew : ∀ a b, R a b = -R b a)
    (away : ∀ a b, P.owner a ≠ some i → P.owner b ≠ some i → R a b = 0)
    (one : ∀ y a b, CyclicFace fs y a b →
      (cut G v).edge y a → (cut G v).edge a b → (cut G v).edge b y →
      P.owner y = some i → P.owner a ≠ some i → P.owner b ≠ some i →
      Q a b + R b y - R a y ≤ 0)
    (two : ∀ u y z, (cut G v).edge u y → (cut G v).edge y z → (cut G v).edge z u →
      P.owner u ≠ some i → P.owner y = some i → P.owner z = some i →
      R u y + R y z - R u z ≤ 0) : lineSum Q (fs.flatMap (P.collarAt i)) ≤ 0 := by
  let inside := fun a => P.owner a = some i
  have out {a b} (ab : (cut G v).edge a b) (ha : inside a) (hb : ¬ inside b) :
      P.owner b = none := by
    cases e : P.owner b with
    | none => rfl
    | some j => exact (hb (P.owners_along ha ab (P.owner_tag e).1)).elim
  have part (a b d : V) (ab : (cut G v).edge a b) (da : (cut G v).edge d a) :
      lineSum Q (P.oppositeAt i a b d) =
        if inside a ∧ ¬ inside b ∧ ¬ inside d then Q b d else 0 := by
    have eq : (P.owner a = some i ∧ P.owner b = none ∧ P.owner d = none) ↔
        (inside a ∧ ¬ inside b ∧ ¬ inside d) := by
      constructor
      · rintro ⟨ha,hb,hd⟩
        exact ⟨ha,by simp [inside,hb],by simp [inside,hd]⟩
      · rintro ⟨ha,hb,hd⟩
        exact ⟨ha,out ab ha hb,out ((cut G v).symm da) ha hd⟩
    unfold Setup.oppositeAt
    simp only [eq]
    split <;> simp [lineSum]
  have align {a b : Int} (h : a ≤ 0) (e : b = a) : b ≤ 0 := by rw [e]; exact h
  have face (a b d : V) (m : (a,b,d) ∈ fs) :
      lineSum Q (P.collarAt i (a,b,d)) + lineSum R (sides (a,b,d)) ≤ 0 := by
    obtain ⟨ab,bd,da⟩ := surface.1 _ m
    change (cut G v).edge a b at ab
    change (cut G v).edge b d at bd
    change (cut G v).edge d a at da
    simp only [Setup.collarAt,line_join,part a b d ab da,part b d a bd ab,part d a b da bd]
    have sab := skew a b
    have sbd := skew b d
    have sda := skew d a
    by_cases ha : inside a <;> by_cases hb : inside b <;> by_cases hd : inside d <;>
      simp [lineSum,sides,ha,hb,hd]
    · exact (P.not_three_owners ab bd da ha hb hd).elim
    · exact align (two d a b da ab bd hd ha hb) (by omega)
    · exact align (two b d a bd da ab hb hd ha) (by omega)
    · have := away b d hb hd
      exact align (one a b d (.inl m) ab bd da ha hb hd) (by omega)
    · exact align (two a b d ab bd da ha hb hd) (by omega)
    · have := away d a hd ha
      exact align (one b d a (.inr (.inr m)) bd da ab hb hd ha) (by omega)
    · have := away a b ha hb
      exact align (one d a b (.inr (.inl m)) da ab bd hd ha hb) (by omega)
    · rw [away a b ha hb,away b d hb hd,away d a hd ha]
      omega
  have total (T : List (Face V)) (sub : T ⊆ fs) :
      lineSum Q (T.flatMap (P.collarAt i)) + lineSum R (T.flatMap sides) ≤ 0 := by
    induction T with
    | nil => simp [lineSum]
    | cons t T ih =>
      have h := face t.1 t.2.1 t.2.2 (sub List.mem_cons_self)
      change lineSum Q (P.collarAt i t) + lineSum R (sides t) ≤ 0 at h
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [List.flatMap_cons,List.flatMap_cons,line_join,line_join]
      omega
  have rim (j : Seat) : P.owner (x j) ≠ some i := by
    have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
    simp [Setup.owner,tag_pin _ _ pin]
  have boundary (j k) := away _ _ (rim j) (rim k)
  have zero : lineSum R (border x) = 0 := by simp [lineSum,border,boundary]
  obtain ⟨inner,order⟩ := surface.2
  let w := fun e : Edge V => R e.1 e.2
  have cancel : lineSum R (inner.map Prod.swap) = -lineSum R inner :=
    Ten.sum_opposite w skew inner
  have bal : lineSum R (fs.flatMap sides) =
      lineSum R (border x ++ inner ++ inner.map Prod.swap) := Ten.perm_sum (order.map w)
  rw [line_join,line_join,zero,cancel] at bal
  have all := total fs (fun _ m => m)
  exact align all (by omega)

end Xinghan.Joint
