import FifteenLatitudeSpread

/-!
沿最后一圈把南极各条边全部核准，得到任意整数模数的势函数。因此在最省修复下，从任意偏移边沿三角面逐步走，可以触及全部偏移边。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

open Xinghan.Marked.Latitude.Site

variable {u v a b : Site n (k+1)}

variable {W : Site n (k+1) → Site n (k+1) → Int} {d : Int}
  {f : Site n (k+1) → Int}

theorem bottom (s : Gauge.skew (net h (k+1)) d W) (m : Gauge.flat (faces n k) d W)
    (i : Fin n) :
    Fit d W (place h W) south (ring (last k) i) := by
  obtain ⟨j,t⟩ := i
  induction j with
  | zero =>
    change d ∣ W south (ring (last k) (origin h)) -
      (atRing W (origin h) k - (atRing W (origin h) k - W south (ring (last k) (origin h))))
    exact ⟨0,by omega⟩
  | succ l ih =>
    let i : Fin n := ⟨l,by omega⟩
    have q : (⟨l+1,t⟩ : Fin n) = successor i := by
      apply Fin.ext
      simp only [successor,i,ite_eq_left t]
    rw [q]
    exact third m (Meeting.spin (floor k i))
      (rev s (.inl (.rim _ _)) (rows s m _ i)) (rev s (.inl (.bottom rfl _)) (ih i.isLt))

theorem all_borders (s : Gauge.skew (net h (k+1)) d W) (m : Gauge.flat (faces n k) d W)
    (e : Border a b) : Fit d W (place h W) a b := by
  cases e with
  | @top r t i =>
    have w : r=first k := Fin.ext t
    subst r
    exact top h W _
  | @bottom r t i =>
    have w : r=last k := Fin.ext (Nat.succ.inj t)
    subst r
    exact bottom s m _
  | rim r i => exact rows s m _ _
  | @across r t u i j e =>
    let x : Fin k := ⟨r.val,by omega⟩
    have a : r=x.castSucc := Fin.ext rfl
    have b : t=x.succ := Fin.ext u.symm
    rw [a,b]
    rcases e with rfl|rfl
    · exact vertical h W _ _
    exact rev s (.inr (.across rfl (.inr rfl))) (down_right s m x (rows s m _) _)

theorem exact (h : 2≤n) (k : Nat) : Gauge.exact_table (net h (k+1)) (faces n k) := by
  intro d W s m
  refine ⟨place h W,?_⟩
  intro a b e
  rcases e with e|e
  · exact all_borders s m e
  exact rev s (.inl e) (all_borders s m e)

theorem together (o : n%2=1) (m : Path c (k+1)) (e : outer h c k a b) (t : outer h c k u v) :
    Meeting.Link (faces n k) (Meeting.sides (changed c)) a b u v := by
  have z := full h o m (false,false)
  exact (Meeting.same (real h k) (exact h k) (Meeting.symmetric_of_split z.1)
    (Meeting.required z (real h k)) e t).mp (one_band o m e t)

end Xinghan.Marked.Latitude
