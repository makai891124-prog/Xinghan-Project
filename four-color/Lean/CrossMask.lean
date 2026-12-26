import ThreeCount

/-!
# 只有两张第一位读数时，另外两个方向能走多远

先不要求平面性。每个横向投影组至多各取两侧一份实现，非平凡的横向步
必恰好改变两张读数不同的整个点集。若这组点跨过两个色类，两个横向
方向在同一份实现上便不能同时可动。
-/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Link Two switchAt)
open Reading
open Classical

variable {V : Type} {E : V → V → Prop} {pin : V → Prop}
  {b c d f : V → Color} {m n : V → Bool} {r : Reading}
  {l : List V} {S : List (V → Color)} {u v : V}

def TwoMasks (E : V → V → Prop) (pin : V → Prop) (b : V → Color) (m n : V → Bool) :=
  ∀ d, Proper E d → Same pin b d → mask d = m ∨ mask d = n

def Mixed (m n : V → Bool) := ∃ u v, m u ≠ n u ∧ m v ≠ n v ∧ m u ≠ m v

theorem TwoMasks.row_le_two (two : TwoMasks E pin b m n) (full : Full E pin b S)
    (nd : S.Nodup) (c : V → Color) (other : r ≠ fst) :
    Sieve.count S (IsRow c r) ≤ 2 := by
  let R := Sieve.restrictTo S (IsRow c r)
  have nr : R.Nodup := nd.filter _
  have inj : (R.map mask).Nodup := by
    apply List.pairwise_map.mpr
    refine nr.imp_of_mem ?_
    intro i j hi hj diff eq
    have ei := (Clauses.mem_restrict.mp hi).2
    have ej := (Clauses.mem_restrict.mp hj).2
    exact diff (projection_inj other (ei.trans ej.symm) eq)
  have sub : R.map mask ⊆ [m,n] := by
    intro _ h
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨hd,sd⟩ := (full d).mp (Clauses.mem_restrict.mp mem).1
    simpa using two d hd sd
  simpa [Sieve.count,R] using inj.length_le_of_subset sub

theorem TwoMasks.free_le_one (two : TwoMasks E pin b m n)
    (support : ∀ i, ¬ pin i → i ∈ l) (full : Full E pin b S) (nd : S.Nodup)
    (mc : c ∈ S) (other : r ≠ fst) : freeCount support E c r ≤ 1 := by
  have bound := two.row_le_two full nd c other
  rw [row_count support full nd mc] at bound
  apply byContradiction
  intro big
  have h : 2 ^ 2 ≤ 2 ^ freeCount support E c r :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem TwoMasks.sides (two : TwoMasks E pin b m n)
    (hc : Proper E c) (sc : Same pin b c) (hd : Proper E d) (sd : Same pin b d)
    (ne : mask c ≠ mask d) :
    (mask c = m ∧ mask d = n) ∨ (mask c = n ∧ mask d = m) := by
  rcases two c hc sc with a|a <;> rcases two d hd sd with z|z
  · exact (ne (a.trans z.symm)).elim
  · exact .inl ⟨a,z⟩
  · exact .inr ⟨a,z⟩
  · exact (ne (a.trans z.symm)).elim

theorem TwoMasks.changed_iff (two : TwoMasks E pin b m n)
    (sc : Same pin b c) (go : Actual E pin c d) (ne : mask c ≠ mask d) (v : V) :
    c v ≠ d v ↔ m v ≠ n v := by
  obtain ⟨hc,hd,s,⟨r',hr⟩⟩ := go.common
  have other : r' ≠ fst := by rintro rfl; exact ne hr
  have same : c v = d v ↔ mask c v = mask d v :=
    ⟨fun e => congrArg Prod.fst e,fun e =>
      two_projections (a := c v) (b := d v) other (congrFun hr v) e⟩
  refine (not_congr same).trans ?_
  rcases two.sides hc sc hd (fun i h => (s i h).trans (sc i h)) ne with ⟨a,z⟩|⟨a,z⟩
  · rw [a,z]
  · rw [a,z,ne_comm]


theorem actual_changes {a z : Color} (ne : a ≠ z) (v : V) :
    c v ≠ switchAt E c a z u v ↔ Link E c a z u v := by
  constructor
  · exact fun diff => byContradiction (fun no => diff (Kempe.paint_out no).symm)
  · intro path
    rw [switchAt,Kempe.paint_in path]
    rcases path.ends with e|e
    · rw [e,Kempe.flip_left]
      exact ne
    · rw [e,Kempe.flip_right]
      exact Ne.symm ne

theorem TwoMasks.link_iff (two : TwoMasks E pin b m n)
    (hc : Proper E c) (sc : Same pin b c) {a z : Color}
    (cross : a.1 ≠ z.1) (start : Two c a z u) (free : ∀ i, Link E c a z u i → ¬ pin i)
    (v : V) : Link E c a z u v ↔ m v ≠ n v := by
  have ne : a ≠ z := fun e => cross (congrArg Prod.fst e)
  have go : Actual E pin c (switchAt E c a z u) := ⟨hc,u,a,z,ne,start,free,rfl⟩
  have diff : mask c ≠ mask (switchAt E c a z u) :=
    fun eq => cross ((switch_projection_iff E fst start).mp eq)
  exact (actual_changes ne v).symm.trans (two.changed_iff sc go diff v)

theorem TwoMasks.common_support (two : TwoMasks E pin b m n)
    {g : V → Color} (sc : Same pin b c) (sf : Same pin b f)
    (left : Actual E pin c d) (right : Actual E pin f g)
    (a : mask c ≠ mask d) (z : mask f ≠ mask g) :
    (fun v => c v ≠ d v) = (fun v => f v ≠ g v) :=
  funext fun i => propext ((two.changed_iff sc left a i).trans (two.changed_iff sf right z i).symm)

/-- 横向步的保留读数在整个差异集上取同一个值。 -/
theorem TwoMasks.flat (two : TwoMasks E pin b m n)
    (sc : Same pin b c) (go : Within E pin r c d) (other : r ≠ fst)
    (hu : m u ≠ n u) (hv : m v ≠ n v) : projection r c u = projection r c v := by
  obtain ⟨h,eq⟩ := go
  obtain ⟨s,_,unique⟩ := h.unique_projection
  have diff : mask c ≠ mask d := fun same => other ((unique r eq).trans (unique fst same).symm)
  have move := two.changed_iff sc h diff
  obtain ⟨_,i,a,z,az,start,_,rfl⟩ := h
  have base : (rename r a).1 = (rename r z).1 := (switch_projection_iff E r start).mp eq
  have linked (j : V) (hj : m j ≠ n j) : projection r c j = (rename r a).1 := by
    have step := (actual_changes (u := i) (E := E) az j).mp ((move j).mpr hj)
    change (rename r (c j)).1 = _
    rcases step.ends with e|e
    · rw [e]
    · rw [e,base]
  exact (linked u hu).trans (linked v hv).symm

theorem TwoMasks.no_fork (two : TwoMasks E pin b m n) (mix : Mixed m n)
    (sc : Same pin b c) (left : Within E pin snd c d) (right : Within E pin parity c f) :
    False := by
  obtain ⟨u,v,hu,hv,h⟩ := mix
  have one := two.flat sc left (by decide) hu hv
  have alt := two.flat sc right (by decide) hu hv
  have eq := two_projections (a := c u) (b := c v) (r := snd) (s := parity) (by decide) one alt
  have same : mask c u = mask c v := congrArg Prod.fst eq
  rcases two c left.1.1 sc with e|e
  · rw [e] at same
    exact h same
  · rw [e] at same
    rw [same] at hu
    cases a : m u <;> cases b : m v <;> cases j : n v <;> simp_all


theorem move_of_positive (support : ∀ i, ¬ pin i → i ∈ l) (full : Full E pin b S)
    (nd : S.Nodup) (mc : c ∈ S) (pos : 0 < freeCount support E c r) :
    ∃ d, Within E pin r c d := by
  have size : 1 < Sieve.count S (IsRow c r) := by
    rw [row_count support full nd mc]
    have size : 2 ^ 1 ≤ 2 ^ freeCount support E c r := Nat.pow_le_pow_right (by decide) pos
    exact size
  have partner : ∃ d ∈ S, IsRow c r d ∧ d ≠ c := by
    apply byContradiction
    intro none
    have eq : Sieve.count S (IsRow c r) = Sieve.count S (fun d => d = c) :=
      Sieve.count_congr (fun d m =>
        ⟨fun row => byContradiction (fun ne => none ⟨d,m,row,ne⟩),fun h => by rw [h]; exact rfl⟩)
    rw [eq,one_copy nd mc] at size
    omega
  obtain ⟨d,md,row,ne⟩ := partner
  obtain ⟨hc,sc⟩ := (full _).mp mc
  obtain ⟨hd,sd⟩ := (full _).mp md
  have path := (within_iff support r).mpr
    ⟨hc,hd,fun i m => (sd i m).trans (sc i m).symm,row.symm⟩
  cases path with
  | stay => exact (ne rfl).elim
  | next go _ => exact ⟨_,go⟩

theorem TwoMasks.other_sum (two : TwoMasks E pin b m n) (mix : Mixed m n)
    (support : ∀ i, ¬ pin i → i ∈ l) (full : Full E pin b S) (nd : S.Nodup) (mc : c ∈ S) :
    freeCount support E c snd + freeCount support E c parity ≤ 1 := by
  have one := two.free_le_one support full nd mc (r := snd) (by decide)
  have alt := two.free_le_one support full nd mc (r := parity) (by decide)
  apply byContradiction
  intro no
  obtain ⟨_,left⟩ := move_of_positive support full nd mc (r := snd) (by omega)
  obtain ⟨_,right⟩ := move_of_positive support full nd mc (r := parity) (by omega)
  exact two.no_fork mix ((full _).mp mc).2 left right

theorem TwoMasks.volume_le (two : TwoMasks E pin b m n) (mix : Mixed m n)
    (support : ∀ i, ¬ pin i → i ∈ l) (full : Full E pin b S) (nd : S.Nodup) (mc : c ∈ S) :
    volume support E c ≤ 2 ^ freeCount support E c fst + 1 := by
  have h := two.other_sum mix support full nd mc
  have bound (x : Nat) (le : x ≤ 1) : 2 ^ x = x + 1 := by
    have cases : x = 0 ∨ x = 1 := by omega
    rcases cases with rfl | rfl <;> rfl
  unfold volume
  dsimp only
  rw [bound (freeCount support E c snd) (by omega),
    bound (freeCount support E c parity) (by omega)]
  have pos : 0 < (2 : Nat) ^ freeCount support E c fst := Nat.pow_pos (by decide)
  omega


def Crosses (E : V → V → Prop) (pin : V → Prop) (b : V → Color) :=
  ∃ c d, Same pin b c ∧ Actual E pin c d ∧ mask c ≠ mask d

theorem Chain.fixes_pin (path : Chain E (Actual E pin) c d) : Same pin c d := by
  induction path with
  | stay => exact fun _ _ => rfl
  | next go _ ih => exact fun u h => (ih u h).trans (go.common.2.2.1 u h)

theorem crossing_of_path (sc : Same pin b c) (path : Chain E (Actual E pin) c d)
    (diff : mask c ≠ mask d) : Crosses E pin b := by
  induction path with
  | stay => exact (diff rfl).elim
  | @next c k d go _ ih =>
    by_cases eq : mask c = mask k
    · exact ih (fun i h => (go.common.2.2.1 i h).trans (sc i h))
        (fun e => diff (eq.trans e))
    · exact ⟨c,k,sc,go,eq⟩

/-- 两块之间只要有一处真实跨越，任意两份实现就能先在块内行走，
    再跨越，最后仍在块内行走。 -/
theorem TwoMasks.connected (two : TwoMasks E pin b m n)
    (support : ∀ i, ¬ pin i → i ∈ l) (cross : Crosses E pin b)
    (hc : Proper E c) (sc : Same pin b c) (hd : Proper E d) (sd : Same pin b d) :
    Chain E (Actual E pin) c d := by
  obtain ⟨g,h,sg,step,across⟩ := cross
  obtain ⟨hg,hh,s,⟨r,eq⟩⟩ := step.common
  have sh : Same pin b h := fun i p => (s i p).trans (sg i p)
  have row {i j : V → Color} (hi : Proper E i) (si : Same pin b i)
      (hj : Proper E j) (sj : Same pin b j) (e : mask i = mask j) :
      Chain E (Actual E pin) i j :=
    projection_connect support hi hj (fun k t => (sj k t).trans (si k t).symm) (r := fst) e
  by_cases same : mask c = mask d
  · exact row hc sc hd sd same
  have orient : (mask c = mask g ∧ mask d = mask h) ∨
      (mask c = mask h ∧ mask d = mask g) := by
    rcases two.sides hc sc hd sd same with ⟨a,z⟩|⟨a,z⟩ <;>
      rcases two.sides hg sg hh sh across with ⟨i,j⟩|⟨i,j⟩ <;> simp [a,z,i,j]
  rcases orient with ⟨a,z⟩|⟨a,z⟩
  · exact (row hc sc hg sg a).append (.next step (row hh sh hd sd z.symm))
  · have back := projection_connect support hh hg (fun i p => (s i p).symm) eq.symm
    exact (row hc sc hh sh a).append (back.append (row hg sg hd sd z.symm))

theorem TwoMasks.access_iff (two : TwoMasks E pin b m n)
    (support : ∀ i, ¬ pin i → i ∈ l)
    (hc : Proper E c) (sc : Same pin b c) (hd : Proper E d) (sd : Same pin b d) :
    Chain E (Actual E pin) c d ↔ mask c = mask d ∨ Crosses E pin b := by
  constructor
  · intro path
    exact or_iff_not_imp_left.mpr (crossing_of_path sc path)
  · rintro (same|cross)
    · exact projection_connect support hc hd
        (fun i p => (sd i p).trans (sc i p).symm) (r := fst) same
    · exact two.connected support cross hc sc hd sd


/-- 一次跨越使整个差异集成为精确双色分量。只要出界，邻点就必须
    避开这两种颜色。 -/
theorem TwoMasks.crossing_pair (two : TwoMasks E pin b m n)
    (sc : Same pin b c) (go : Actual E pin c d) (diff : mask c ≠ mask d) :
    ∃ u a z, a.1 ≠ z.1 ∧ (∀ i, Link E c a z u i ↔ m i ≠ n i) ∧
      (∀ i j, m i ≠ n i → m j = n j → Kempe.Adj E i j → ¬ Two c a z j) := by
  obtain ⟨hc,u,a,z,_,start,free,rfl⟩ := go
  have az : a.1 ≠ z.1 := fun e => diff ((switch_projection_iff E fst start).mpr e)
  have iffLink := two.link_iff hc sc az start free
  exact ⟨u,a,z,az,iffLink,fun i j hi hj edge ok =>
    (iffLink j).mp (((iffLink i).mpr hi).step edge ok) hj⟩

theorem TwoMasks.crossing_geometry (two : TwoMasks E pin b m n) (cross : Crosses E pin b)
    (hu : m u ≠ n u) (hv : m v ≠ n v) :
    Kempe.Walk E (fun i => m i ≠ n i) u v ∧ (E u v → m u ≠ m v) := by
  obtain ⟨c,d,sc,go,diff⟩ := cross
  obtain ⟨w,a,z,az,link,_⟩ := two.crossing_pair sc go diff
  have path (i : V) (h : m i ≠ n i) : Kempe.Walk E (fun j => m j ≠ n j) w i :=
    Fixed.stay_inside ((link i).mpr h) (fun j walk => (link j).mp walk)
  refine ⟨(Reduction.reverse_walk (path u hu)).append (path v hv),?_⟩
  intro edge same
  have ne := go.1 u v edge
  have bad : mask c u ≠ mask c v := by
    unfold mask
    rcases ((link u).mpr hu).ends with e|e <;> rcases ((link v).mpr hv).ends with k|k
    · exact (ne (e.trans k.symm)).elim
    · rw [e,k]; exact az
    · rw [e,k]; exact Ne.symm az
    · exact (ne (e.trans k.symm)).elim
  rcases two c go.1 sc with first|second
  · exact bad (by rw [first,same])
  · rw [second] at bad
    rw [same] at hu
    cases h : m v <;> cases t : n u <;> cases s : n v <;> simp_all

end Xinghan.BitFiber
