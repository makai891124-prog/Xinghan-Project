import Core
namespace Xinghan.Surgery
open scoped Classical

variable {P S : ℕ → Prop} {x y m : ℕ}

theorem along (d : Drop P x y) : Access P x ↔ Access P y := by
  induction d with
  | stop => exact Iff.rfl
  | step h _ ih => exact Iff.trans ⟨Access.up h,Access.down h⟩ ih

theorem outside (acc : Access P x) (hx : S x) (hz : ¬ S 0)
    (up : ClosedUp P S) : ∃ u v, S u ∧ Edge P u v ∧ ¬S v := by
  induction acc with
  | zero => exact (hz hx).elim
  | @down u v h _ ih =>
    by_cases hv : S v
    · exact ih hv
    exact ⟨u,v,hx,h,hv⟩
  | up h _ ih => exact ih (up _ _ h hx)

def CutTest (P : ℕ → Prop) : Prop :=
  ∀ S : ℕ → Prop, (∃ x, S x) → (∀ x, S x → ¬Live P x) → ClosedUp P S →
    ∃ u v, S u ∧ Edge P u v ∧ ¬S v

theorem cut_iff (e : Expand P) (p : ManyParents P) (z : Live P 0) :
    (∀ x, Access P x) ↔ CutTest P := by
  constructor
  · rintro a S ⟨x,h⟩ b u
    exact outside (a x) h (fun g => b 0 g z) u
  · intro h x
    by_contra bad
    have b (y) (hy : ¬ Access P y) (l : Live P y) : False := by
      obtain ⟨w,_,_,d,g⟩ := same_component e p l z 0
      exact hy ((along d).mp ((along g).mpr .zero))
    obtain ⟨u,v,hu,g,hv⟩ := h (fun t => ¬Access P t) ⟨x,bad⟩ b
      (fun _ _ f n k => n (.up f k))
    exact hv (fun k => hu (.down g k))

def stopAt (P : ℕ → Prop) (m : ℕ) := ∀ y, ¬Edge P m y

theorem descend_lt (h : Edge P x y) : y < x := by
  unfold Edge Pair at h
  omega

theorem merge_drop {z : ℕ} (d : Drop P x y) (g : Drop P y z) : Drop P x z := by
  induction d with
  | stop => exact g
  | step e _ ih => exact .step e (ih g)

theorem first_step {a b : ℕ} (g : Drop P a b) (h : a ≠ b) :
    ∃ v, Edge P a v ∧ Drop P v b := by
  cases g with
  | stop => contradiction
  | @step _ v _ f t => exact ⟨v,f,t⟩

/-- Select the first exit from a basin inside a downward-closed domain. -/
theorem exit_fork (D : ℕ → Prop) (hd : ∀ r s, D r → Edge P r s → D s)
    (hm : stopAt P m)
    (h : ∃ r, D r ∧ Drop P r m ∧ ∃ y, Edge P r y ∧ ¬Drop P y m) :
    ∃ r, D r ∧ Drop P r m ∧ ¬Join P r := by
  let r := Nat.find h
  obtain ⟨dr,g,y,hy,ny⟩ := Nat.find_spec h
  change D r at dr
  change Drop P r m at g
  change Edge P r y at hy
  have hne : r ≠ m := by
    intro he
    rw [he] at hy
    exact hm y hy
  obtain ⟨b,hb,t⟩ := first_step g hne
  refine ⟨r,dr,g,?_⟩
  intro j
  obtain ⟨k,bk,yk⟩ := j _ _ hb hy
  apply ny
  apply merge_drop yk
  have aux {a z : ℕ} (d : Drop P a z) (lt : a < r) (da : D a) (a0 : Drop P a m) :
      Drop P z m := by
    induction d with
    | stop => exact a0
    | @step u v w f _ ih =>
      refine ih ((descend_lt f).trans lt) (hd _ _ da f) ?_
      by_contra n
      exact Nat.find_min h lt ⟨da,a0,v,f,n⟩
  exact aux bk (descend_lt hb) (hd _ _ dr hb) t

theorem exceptional_fork (n : ¬Live P m) (c : Access P m) (hm : stopAt P m)
    (hpos : 0 < m) : ∃ r, ¬ Live P r ∧ Drop P r m ∧ ¬Join P r := by
  have hz : ¬Basin P m 0 := fun d => hpos.not_ge (le_drop d)
  obtain ⟨r,y,d,f,ny⟩ := outside (S:=Basin P m) c (.stop m) hz (close_basin P m)
  obtain ⟨a,_,da,j⟩ := exit_fork (fun _ => True) (fun _ _ _ _ => trivial)
    hm ⟨r,trivial,d,y,f,ny⟩
  exact ⟨a,fun h => n (live_path da h),da,j⟩

theorem live_fork (e : Expand P) (p : ManyParents P) (z : Live P 0)
    (l : Live P m) (hm : stopAt P m) (hpos : 0 < m) :
    ∃ r, Live P r ∧ Drop P r m ∧ ¬Join P r := by
  obtain ⟨r,_,l',d,g⟩ := same_component e p l z 0
  have hd (x y : ℕ) (v : Live P x) (f : Edge P x y) : Live P y :=
    live_path (.step f (.stop _)) v
  apply exit_fork _ hd hm
  by_contra hn
  have all {a t : ℕ} (k : Drop P a t) (ha : Live P a) (b : Drop P a m) :
      Drop P t m := by
    induction k with
    | stop => exact b
    | @step u v w f _ ih =>
      refine ih (hd _ _ ha f) ?_
      by_contra nv
      exact hn ⟨u,ha,b,v,f,nv⟩
  exact hpos.not_ge (le_drop (all g l' d))

end Xinghan.Surgery
