import ElevenRoadFork

/-!
# 唯一丢失入口处，分量内邻点沿三角面连通

固定门 b。对任意不含边界点的邻点集合，沿有向三角面计进出，
两项相等。因此两个不相通的内部扇区各要占去一次门的出边重数。
-/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two Link Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit Good)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u y z w : V}
  {P : Setup G v x l f c} {σ τ ρ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}


open Xinghan.Ten (Face sides border)

noncomputable def fanOut (b : V) (S : V → Prop) (y u z : V) : Int :=
  unitOf (u = b ∧ S y ∧ ¬ S z)

noncomputable def fanPos (b : V) (S : V → Prop) (f : Face V) :=
  fanOut b S f.1 f.2.1 f.2.2 + fanOut b S f.2.1 f.2.2 f.1 + fanOut b S f.2.2 f.1 f.2.1

noncomputable def fanNeg (b : V) (S : V → Prop) (f : Face V) :=
  fanOut b S f.2.2 f.2.1 f.1 + fanOut b S f.1 f.2.2 f.2.1 + fanOut b S f.2.1 f.1 f.2.2

theorem fan_balance (surface : Surface (cut G v).edge x fs)
    (b : V) (S : V → Prop) (rim : ∀ j, ¬ S (x j)) :
    (fs.map (fanPos b S)).sum = (fs.map (fanNeg b S)).sum := by
  let W := fun y u => unitOf (u = b ∧ S y) - unitOf (y = b ∧ S u)
  have eq (a d e) :
      W a d + W d e + W e a = fanPos b S (a,d,e) - fanNeg b S (a,d,e) := by
    simp only [W,fanPos,fanNeg,fanOut,unitOf]
    grind only
  have total (l : List (Face V)) :
      lineSum W (l.flatMap sides) = (l.map (fanPos b S)).sum - (l.map (fanNeg b S)).sum := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      obtain ⟨a,d,e⟩ := t
      rw [List.flatMap_cons,line_join,ih,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      have h : lineSum W (sides (a,d,e)) = fanPos b S (a,d,e) - fanNeg b S (a,d,e) := by
        simpa [lineSum,sides,Int.add_assoc] using eq a d e
      omega
  have zero : lineSum W (border x) = 0 := by simp [lineSum,border,W,rim,unitOf]
  obtain ⟨inner,order⟩ := surface.2
  let w := fun e : V × V => W e.1 e.2
  have cancel : lineSum W (inner.map Prod.swap) = -lineSum W inner :=
    Ten.sum_opposite w (fun _ _ => by simp only [w,W]; omega) inner
  have bal : lineSum W (fs.flatMap sides) =
      lineSum W (border x ++ inner ++ inner.map Prod.swap) := Ten.perm_sum (order.map w)
  rw [line_join,line_join,zero,cancel,total] at bal
  omega

theorem fan_charge (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (S : V → Prop) (rim : ∀ j, ¬ S (x j))
    (yes : ∃ y, (cut G v).edge b y ∧ S y) (no : ∃ y, (cut G v).edge b y ∧ ¬ S y) :
    1 ≤ (fs.map (fanPos b S)).sum := by
  obtain ⟨y,z,my,mz,face⟩ := links b S yes no
  have pos (l : List (Face V)) (m : CyclicFace l y b z ∨ CyclicFace l y z b) :
      0 < (l.map (fanPos b S)).sum + (l.map (fanNeg b S)).sum := by
    have lo (t : Face V) : 0 ≤ fanPos b S t ∧ 0 ≤ fanNeg b S t := by
      simp only [fanPos,fanNeg,fanOut,unitOf]; grind only
    have pick {t : Face V} (mt : t ∈ l) (h : 0 < fanPos b S t + fanNeg b S t) :
        0 < (l.map (fanPos b S)).sum + (l.map (fanNeg b S)).sum := by
      clear m
      induction l with
      | nil => contradiction
      | cons a l ih =>
        have bound (w : List (Face V)) : 0 ≤ (w.map (fanPos b S)).sum + (w.map (fanNeg b S)).sum := by
          induction w with
          | nil => simp
          | cons d w rest =>
            rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
            have := lo d
            omega
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
        rcases List.mem_cons.mp mt with rfl|k
        · have := bound l; omega
        · have := lo a; have := ih k; omega
    rcases m with (m|m|m)|(m|m|m) <;> apply pick m <;>
      simp only [fanPos,fanNeg,fanOut,unitOf] <;> grind only
  have h := pos fs face
  have := fan_balance surface b S rim
  omega


theorem Setup.fan_partition (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (ob : P.owner b ≠ some i) (test : V → Prop) (yes : test b)
    (count : lineSum (fun a _ => unitOf (test a)) (fs.flatMap (P.collarAt i)) = 1)
    (S : V → Prop)
    (same : ∀ y z, P.owner y = some i → P.owner z = some i → CyclicFace fs y b z → (S y ↔ S z))
    (by' : (cut G v).edge b y) (bz : (cut G v).edge b z)
    (my : P.owner y = some i) (mz : P.owner z = some i) (sy : S y) : S z := by
  apply byContradiction
  intro nz
  let L := fun y => P.owner y = some i ∧ S y
  let R := fun y => P.owner y = some i ∧ ¬ S y
  let W := fun a (_ : V) => unitOf (test a)
  have left := fan_charge surface links L (fun j h => P.rim_outside i j h.1)
    ⟨y,by',my,sy⟩ ⟨z,bz,fun h => nz h.2⟩
  have right := fan_charge surface links R (fun j h => P.rim_outside i j h.1)
    ⟨z,bz,mz,nz⟩ ⟨y,by',fun h => h.2 sy⟩
  have one (a u d) (m : CyclicFace fs a u d) (au : (cut G v).edge a u) (da : (cut G v).edge d a) :
      fanOut b L a u d + fanOut b R a u d ≤ lineSum W (P.oppositeAt i a u d) := by
    have lo : 0 ≤ lineSum W (P.oppositeAt i a u d) := by
      unfold Setup.oppositeAt
      split
      · simpa [lineSum,W] using unit_nonneg (test u)
      · exact Int.le_refl _
    by_cases e : u = b
    · subst u
      by_cases ma : P.owner a = some i
      · by_cases md : P.owner d = some i
        · have eq := same a d ma md m
          simpa [fanOut,L,R,ma,md,eq,unitOf] using lo
        have out {k} (adj : (cut G v).edge a k) (off : P.owner k ≠ some i) :
            P.owner k = none := by
          cases h : P.owner k with
          | none => rfl
          | some j => exact (off (P.owners_along ma adj (P.owner_tag h).1)).elim
        by_cases p : S a <;> simp [Setup.oppositeAt,ma,out au ob,out ((cut G v).symm da) md,
          fanOut,L,R,p,lineSum,W,yes,unitOf]
      · simpa [L,R,fanOut,unitOf,ma] using lo
    · simpa [fanOut,unitOf,e] using lo
  have all (ts : List (Face V)) (sub : ts ⊆ fs) :
      (ts.map (fanPos b L)).sum + (ts.map (fanPos b R)).sum ≤
        lineSum W (ts.flatMap (P.collarAt i)) := by
    induction ts with
    | nil => exact Int.le_refl _
    | cons t ts ih =>
      obtain ⟨a,u,d⟩ := t
      have m := sub List.mem_cons_self
      obtain ⟨au,ud,da⟩ := surface.1 _ m
      have f := one a u d (.inl m) au da
      have g := one u d a (.inr (.inr m)) ud au
      have h := one d a u (.inr (.inl m)) da ud
      have tail := ih (fun _ w => sub (List.mem_cons_of_mem _ w))
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.flatMap_cons,line_join]
      simp only [Setup.collarAt,line_join,fanPos] at *
      omega
  have bound := all fs (fun _ h => h)
  change lineSum W _ = 1 at count
  omega

end Xinghan.Joint
