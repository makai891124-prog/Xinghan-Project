import ThirteenFinish

/-!
# 两次精确平分

在同一个有限状态空间里，有单射能翻转谓词就足够证明精确平分。
先在全体实现上做一次，再在同一个半区里做一次。不计算任何状态表。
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
open Xinghan.Ten (stamp Time)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V}

def Halves {X : Type} (S T : X → Prop) : Prop :=
  ∃ F : X → X, Function.Injective F ∧ ∀ a, S a → S (F a) ∧ (T (F a) ↔ ¬ T a)

theorem Halves.rigid {X : Type} {S T U : X → Prop} {L : List X}
    (nd : L.Nodup) (covers : ∀ a, a ∈ L)
    (left : Halves S T) (right : Halves S U)
    (sub : ∀ a, S a → T a → U a) :
    ∀ a, S a → U a → T a := by
  obtain ⟨f,fi,hf⟩ := left
  obtain ⟨g,gi,hg⟩ := right
  let M := L.filter fun a => decide (S a ∧ ¬ T a)
  have mem (a) : a ∈ M ↔ S a ∧ ¬ T a := by simp [M,covers]
  have k {x} (m : x ∈ M) : S (g (f x)) ∧ ¬ U (g (f x)) := by
    obtain ⟨s,t⟩ := (mem _).mp m
    obtain ⟨p,q⟩ := hf x s
    obtain ⟨v,w⟩ := hg _ p
    exact ⟨v,fun h => (w.mp h) (sub _ p (q.mpr t))⟩
  have into : ∀ x ∈ M, g (f x) ∈ M := by
    intro x m
    have e := k m
    exact (mem _).mpr ⟨e.1,fun d => e.2 (sub _ e.1 d)⟩
  intro a s u
  apply byContradiction
  intro t
  obtain ⟨b,h,rfl⟩ := Twin.closed_onto (g := fun x => g (f x))
    (nd.filter _) (Nat.le_refl M.length) into
    (fun _ _ _ _ h => fi (gi h)) ((mem a).mpr ⟨s,t⟩)
  exact (k h).2 u

theorem Halves.compl {X : Type} {S T : X → Prop} (h : Halves S T) :
    Halves S (fun a => ¬ T a) := by
  obtain ⟨f,inj,h⟩ := h
  exact ⟨f,inj,fun a s => ⟨(h a s).1,not_congr (h a s).2⟩⟩

theorem Setup.equal_parts (P : Setup G v x l f c)
    {S T U : Bits G v x l c → Prop}
    (left : Halves S T) (right : Halves S U)
    (sub : ∀ σ, S σ → T σ → U σ) :
    ∀ σ, S σ → U σ → T σ :=
  Halves.rigid (Fixed.cube_nodup P.key_nd) (Fixed.cube_total P.key_mem) left right sub

theorem same_tag_mask {d : V → Color} {j : K G v x l d}
    (ta : tag (cut G v).edge (lanePin x l) d a = some j)
    (tb : tag (cut G v).edge (lanePin x l) d b = some j) : mask d a = mask d b := by
  have ma := (tag_mem_iff j a).mp ta
  have mb := (tag_mem_iff j b).mp tb
  obtain ⟨o,_,e⟩ := j.property
  rw [e] at ma mb
  have path := (Reduction.reverse_walk ma).append mb
  clear ma mb ta tb
  induction path with
  | start => rfl
  | step _ edge _ ih => exact ih.trans (edge.elim (fun h => h.2) (fun h => h.2.symm))

theorem Setup.half_antipode (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (move : P.half σ u ≠ P.half τ u) :
    ∃ F : Bits G v x l c → Bits G v x l c, Function.Injective F ∧
      (∀ ξ, P.half (F ξ) u ≠ P.half ξ u) ∧
      (∀ ξ a, mask (P.half σ) a ≠ mask (P.half σ) u → P.half (F ξ) a = P.half ξ a) := by
  have all := P.all_live_of_bad bad
  obtain ⟨ps,ss⟩ := P.half_valid (all σ)
  have tagged : tag (cut G v).edge (lanePin x l) (P.half σ) u ≠ none :=
    fun h => move (P.half_static (all σ) (all τ) h).symm
  obtain ⟨j,tj⟩ := Option.ne_none_iff_exists'.mp tagged
  let bits := fun ξ => extract (cut G v).edge (lanePin x l) (P.half σ) (P.half ξ)
  let decode := realize (cut G v).edge (lanePin x l) (P.half σ)
  have eq (ξ) : decode (bits ξ) = P.half ξ := by
    obtain ⟨pt,st⟩ := P.half_valid (all ξ)
    exact recover ps ⟨pt,fun y m => (st _ m).trans (ss _ m).symm,P.half_mask (all ξ) (all σ)⟩
  let shift (ξ) := fun k => bits ξ k ^^ decide (k = j)
  have onto (ξ) : ∃ η, P.half η = decode (shift ξ) :=
    P.half_onto bad (valid (pin := lanePin x l) ps (shift ξ))
  let F := fun ξ => choose (onto ξ)
  have rev (ξ) : P.half (F ξ) = decode (shift ξ) := choose_spec (onto ξ)
  refine ⟨F,?_,?_,?_⟩
  · intro a b e
    have k : shift a = shift b :=
      encoding_inj _ _ _ ((rev a).symm.trans ((congrArg P.half e).trans (rev b)))
    have key : bits a = bits b := by
      funext j
      simpa [shift] using congrFun k j
    exact P.half_inj (all a) (all b) ((eq a).symm.trans ((congrArg decode key).trans (eq b)))
  · intro ξ
    rw [rev,← eq ξ]
    simp [decode,realize,tj,BitFiber.read,change,shift]
  intro ξ a ne
  have m : tag (cut G v).edge (lanePin x l) (P.half σ) a ≠ some j :=
    fun e => ne (same_tag_mask e tj)
  rw [rev,← eq ξ]
  cases e : tag (cut G v).edge (lanePin x l) (P.half σ) a with
  | none => simp [decode,realize,e,BitFiber.read]
  | some k =>
    have diff : k ≠ j := fun h => m (h ▸ e)
    simp [decode,realize,e,BitFiber.read,shift,diff]

/-!
# 交界边及其第三点在前五步带来的三条蕴含

只用三格窗口。用 z 的初色区别两种读法。
-/

theorem three_early {u y z : Time → Ink} (ou : OpenTime u) (oy : OpenTime y)
    (oz : OpenTime z) (uy : ∀ k, u k ≠ y k) (uz : ∀ k, u k ≠ z k)
    (yz : ∀ k, y k ≠ z k) (y0 : y 0 = B ∨ y 0 = C) (z0 : z 0 = B ∨ z 0 = C)
    (hy : hinge (stamp y)) (hz : dimAt (stamp z))
    (hu : dimAt (stamp u) ∨ hinge (stamp u)) :
    (stamp y 5 → (stamp u 0 ↔ dimAt (stamp u))) ∧
    (¬ (stamp u 0 ↔ dimAt (stamp u)) → z 0 = B → ¬ stamp z 4) ∧
    (stamp y 5 → z 0 = C → stamp z 4) := by
  have c₁ := open_cover ou oy uy 0 (by decide)
  have c₂ := open_cover ou oz uz 0 (by decide)
  have c₃ := open_cover oy oz yz 0 (by decide)
  have c₄ := open_cover ou oz uz 1 (by decide)
  change (stamp u 0 ∨ stamp u 1 ∨ stamp u 2) ∨ stamp y 0 ∨ stamp y 1 ∨ stamp y 2 at c₁
  change (stamp u 0 ∨ stamp u 1 ∨ stamp u 2) ∨ stamp z 0 ∨ stamp z 1 ∨ stamp z 2 at c₂
  change (stamp y 0 ∨ stamp y 1 ∨ stamp y 2) ∨ stamp z 0 ∨ stamp z 1 ∨ stamp z 2 at c₃
  change (stamp u 1 ∨ stamp u 2 ∨ stamp u 3) ∨ stamp z 1 ∨ stamp z 2 ∨ stamp z 3 at c₄
  have yb : y 0 = B → ¬ stamp y 1 :=
    fun b h => nomatch ((oy 0 (by decide)).2.mpr b).symm.trans h
  have zb : z 0 = B → ¬ stamp z 1 :=
    fun b h => nomatch ((oz 0 (by decide)).2.mpr b).symm.trans h
  have n₁ : ¬ stamp y 0 := by simp only [stamp]; grind only
  have n₂ : ¬ stamp z 0 := by simp only [stamp]; grind only
  have m := yz 0
  have one : stamp u 1 → ¬ stamp y 1 := fun a b => uy 1 (Eq.trans a (Eq.symm b))
  have two : stamp u 1 → ¬ stamp z 1 := fun a b => uz 1 (Eq.trans a (Eq.symm b))
  have both : stamp y 1 → ¬ stamp z 1 := fun a b => yz 1 (Eq.trans a (Eq.symm b))
  have end' : stamp u 5 → ¬ stamp y 5 := fun a b => uy 5 (Eq.trans a (Eq.symm b))
  have dis : stamp u 4 → ¬ stamp z 4 := fun a b => uz 4 (Eq.trans a (Eq.symm b))
  have u₀ : stamp u 0 → ¬ stamp u 1 ∧ ¬ stamp u 2 := ou.gap 0 (by decide)
  have u₁ : stamp u 1 → ¬ stamp u 3 := fun m => (ou.gap 1 (by decide) m).2
  have u₂ : stamp u 2 → ¬ stamp u 3 ∧ ¬ stamp u 4 := ou.gap 2 (by decide)
  have z₁ : stamp z 1 → ¬ stamp z 3 := fun m => (oz.gap 1 (by decide) m).2
  have z₂ : stamp z 2 → ¬ stamp z 3 ∧ ¬ stamp z 4 := oz.gap 2 (by decide)
  have z₃ : stamp z 3 → ¬ stamp z 4 := fun m => (oz.gap 3 (by decide) m).1
  unfold dimAt hinge at *
  grind only

theorem low_hinge {u z : Time → Ink} (ou : OpenTime u) (oz : OpenTime z)
    (uz : ∀ k, u k ≠ z k) (u0 : u 0 = A) (u1 : u 1 = A) (u5 : u 5 = A)
    (low : ¬ dimAt (stamp u)) (z0 : z 0 = B) (hz : dimAt (stamp z)) :
    hinge (stamp u) := by
  have h := open_cover ou oz uz 0 (by decide)
  change (stamp u 0 ∨ stamp u 1 ∨ stamp u 2) ∨ stamp z 0 ∨ stamp z 1 ∨ stamp z 2 at h
  have z1 : z 1 = C := (oz 0 (by decide)).2.mpr z0
  have z2 : ¬ stamp z 2 := fun h => hz.elim (oz.gap 2 (by decide) h).1 (oz.gap 2 (by decide) h).2
  simp [stamp,u0,u1,z0,z1,show z 2 ≠ D from z2] at h
  exact ⟨(not_or.mp low).1,(not_or.mp low).2,fun e => nomatch u5.symm.trans (e.mp h)⟩

/-! 初始和第五时刻各有一对独立读数。一个谓词用哪一把尺读都可以。 -/

theorem switch_color {s t q : Color}
    (sm : s.1 = q.1) (tm : t.1 = q.1) (st : s ≠ t) :
    t = q ↔ ¬ s = q := by
  have e : s.2 ≠ t.2 := fun h => st (Prod.ext (sm.trans tm.symm) h)
  have d : s.2 ≠ q.2 → t.2 = q.2 := by
    intro he
    exact (Bool.eq_not_of_ne (Ne.symm e)).trans (Bool.eq_not_of_ne (Ne.symm he)).symm
  exact ⟨fun h k => st (k.trans h.symm),fun h => Prod.ext tm (d (fun e => h (Prod.ext sm e)))⟩

theorem Setup.start_bisect (P : Setup G v x l f c) {S : Bits G v x l c → Prop} {q : Color}
    (tu : tag (cut G v).edge (lanePin x l) c u = some j)
    (m : mask c u = q.1)
    (keep : ∀ ξ, S ξ → S (toggleAt j ξ)) :
    Halves S (fun ξ => P.start ξ u = q) := by
  have mm (ξ) : (P.start ξ u).1 = q.1 :=
    (congrFun (valid (pin := lanePin x l) P.proper ξ).2.2 u).trans m
  exact ⟨toggleAt j,fun a b e => (toggle_inverse j a).symm.trans
    ((congrArg (toggleAt j) e).trans (toggle_inverse j b)),
    fun ξ h => ⟨keep ξ h,switch_color (mm ξ) (mm _) ((P.flip_at_tag ξ j u).mpr tu)⟩⟩

theorem Setup.middle_bisect (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    {S : Bits G v x l c → Prop} {q : Color}
    (val : P.half σ u = q) (other : P.half τ u ≠ q)
    (keep : ∀ ξ η, (∀ a, mask (P.half σ) a ≠ mask (P.half σ) u →
      P.half η a = P.half ξ a) → S ξ → S η) :
    Halves S (fun ξ => P.half ξ u = q) := by
  have all := P.all_live_of_bad bad
  obtain ⟨F,inj,flip,out⟩ := P.half_antipode bad (fun e => other (Eq.trans (Eq.symm e) val))
  have m (ξ) : (P.half ξ u).1 = q.1 :=
    (congrFun (P.half_mask (all ξ) (all σ)) u).trans (congrArg Prod.fst val)
  exact ⟨F,inj,fun ξ h =>
    ⟨keep ξ _ (out ξ) h,switch_color (m ξ) (m _) (Ne.symm (flip ξ))⟩⟩

theorem Setup.two_halvings (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (ad : mask c u ≠ (f B).1) (tu : tag (cut G v).edge (lanePin x l) c u = some j)
    (start : P.start σ z = f B) (dy : P.half σ y = f D) (bz : P.half σ z = f B)
    (m : Prop)
    (rules : ∀ ξ,
      (P.half ξ y = f D → (P.start ξ u = f D ↔ m)) ∧
      (¬ (P.start ξ u = f D ↔ m) → P.start ξ z = f B → P.half ξ z ≠ f B) ∧
      (P.half ξ y = f D → P.start ξ z = f C → P.half ξ z = f B)) : False := by
  let S := fun ξ => P.half ξ y = f D
  let U := fun ξ => (P.start ξ u = f D ↔ m)
  have md : mask c u = (f D).1 := by
    rcases P.ad_swap ad tu σ with ⟨_,d⟩|⟨d,_⟩ <;> have h := congrArg Prod.fst d <;> exact h
  have tw : Halves (fun _ => True) U := by
    have h := P.start_bisect (S := fun _ => True) tu md (fun _ _ => trivial)
    by_cases k : m
    · simpa [U,k] using h
    · simpa [U,k] using h.compl
  have uσ : U σ := (rules σ).1 dy
  have ut : ¬ U (toggleAt j σ) := by
    have diff := (P.flip_at_tag σ j u).mpr tu
    have eq (ξ) : (P.start ξ u).1 = (f D).1 :=
      (congrFun (valid (pin := lanePin x l) P.proper ξ).2.2 u).trans md
    have := switch_color (eq σ) (eq _) diff
    unfold U at *
    grind only
  have same : P.start (toggleAt j σ) z = f B := by
    have keep : P.start σ z = P.start (toggleAt j σ) z :=
      byContradiction fun h => ad ((P.tag_mask tu ((P.flip_at_tag σ j z).mp h)).trans
        (P.owner_tag mz).1)
    exact keep.symm.trans start
  have fy := mt (rules (toggleAt j σ)).1 ut
  have fz := (rules (toggleAt j σ)).2.1 ut same
  have th : Halves (fun _ => True) S :=
    P.middle_bisect bad dy fy (fun _ _ _ _ => trivial)
  have iff' : ∀ ξ, U ξ → S ξ :=
    fun ξ => P.equal_parts th tw (fun η _ => (rules η).1) ξ trivial
  have keep : ∀ ξ, S ξ → S (toggleAt i ξ) := by
    intro ξ s
    have eq : P.start ξ u = P.start (toggleAt i ξ) u :=
      byContradiction fun h => ad ((P.tag_mask ((P.flip_at_tag ξ i u).mp h)
        (P.owner_tag my).2).trans (P.owner_tag my).1)
    apply iff'
    unfold U
    rw [← eq]
    exact (rules ξ).1 s
  have c₀ := P.start_bisect (P.owner_tag mz).2 ((P.owner_tag mz).1.trans P.pair) keep
  have b₅ : Halves S (fun ξ => P.half ξ z = f B) := by
    apply P.middle_bisect bad bz fz
    intro ξ η outside s
    have ne : mask (P.half σ) y ≠ mask (P.half σ) z := by
      unfold mask
      rw [dy,bz]
      exact fun h => ad (md.trans h)
    exact (outside y ne).trans s
  have c := P.equal_parts c₀ b₅ (fun ξ s => (rules ξ).2.2 s) σ dy bz
  exact nomatch P.chart.separate (start.symm.trans c)

/-! 一个异侧三角面已经足够。没有对边数上限，也不需要填充证书。 -/

theorem Setup.banned_face (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (ad : mask c u ≠ (f B).1) (tu : tag (cut G v).edge (lanePin x l) c u = some j)
    (uy : (cut G v).edge u y) (uz : (cut G v).edge u z) (yz : (cut G v).edge y z)
    (start : P.start σ z = f B) (dy : P.half σ y = f D) (bz : P.half σ z = f B)
    (hy : ¬ runHit G v x f (P.start σ) 4 y)
    (hu : dimAt (stamp (P.history σ u)) ∨ hinge (stamp (P.history σ u))) : False := by
  have all := P.all_live_of_bad bad
  have hs := all σ
  obtain ⟨ly,lz⟩ := P.finite.2 _ _ yz
  have lu := (P.finite.2 _ _ uy).1
  have yl : hinge (stamp (P.history σ y)) := by
    have h := (P.quiet_four hs ly).mpr hy
    have d : stamp (P.history σ y) 5 := P.chart.separate ((P.five_color_at hs ly).trans dy)
    have a : ¬ stamp (P.history σ y) 3 := fun t => (P.open_time hs ly |>.gap 3 (by decide) t).2 d
    have b : ¬ stamp (P.history σ y) 4 := fun t => (P.open_time hs ly |>.gap 4 (by decide) t).1 d
    exact ⟨a,b,fun eq => h ⟨a,b,eq⟩⟩
  have zh : dimAt (stamp (P.history σ z)) :=
    .inr ((P.open_time hs lz 4 (by decide)).1.mp
      (P.chart.separate ((P.five_color_at hs lz).trans bz)))
  apply P.two_halvings bad my mz ad tu start dy bz (dimAt (stamp (P.history σ u)))
  intro ξ
  have h := all ξ
  have carry {a} (m : a ∈ l) (e : hinge (stamp (P.history σ a))) :
      hinge (stamp (P.history ξ a)) :=
    (P.hinge_iff h m).mp ((P.equal_H h hs m).trans ((P.hinge_iff hs m).mpr e))
  have begin' {a} (m : P.owner a = some i) :
      P.history ξ a 0 = B ∨ P.history ξ a 0 = C :=
    (P.start_inside m ξ).imp (fun t => P.chart.separate ((P.history_ink h 0 (by decide) a).trans t))
      (fun t => P.chart.separate ((P.history_ink h 0 (by decide) a).trans t))
  have ru := P.same_dim hs h lu
  obtain ⟨l,r,w⟩ := three_early (P.open_time h lu) (P.open_time h ly) (P.open_time h lz)
    (P.time_ne h uy) (P.time_ne h uz) (P.time_ne h yz) (begin' my) (begin' mz)
    (carry ly yl) ((P.same_dim hs h lz).mp zh) (hu.imp ru.mp (carry lu))
  have at_y (k : P.half ξ y = f D) : stamp (P.history ξ y) 5 :=
    P.chart.separate ((P.five_color_at h ly).trans k)
  have at_z : P.half ξ z = f B ↔ stamp (P.history ξ z) 4 :=
    ⟨fun k => (P.open_time h lz 4 (by decide)).1.mp
      (P.chart.separate ((P.five_color_at h lz).trans k)),
      fun k => (P.five_color_at h lz).symm.trans
        (congrArg f ((P.open_time h lz 4 (by decide)).1.mpr k))⟩
  have bit : (P.start ξ u = f D ↔ dimAt (stamp (P.history σ u))) ↔
      (stamp (P.history ξ u) 0 ↔ dimAt (stamp (P.history ξ u))) := by
    rw [ru,P.initial_d h]
  exact ⟨fun k => bit.mpr (l (at_y k)),fun n k g =>
    r (mt bit.mpr n) (P.chart.separate ((P.history_ink h 0 (by decide) z).trans k)) (at_z.mp g),
    fun k d => at_z.mpr (w (at_y k) (P.chart.separate ((P.history_ink h 0 (by decide) z).trans d)))⟩

/-!
# 所有十步翻向分量的整数内项为零

只在反设下使用第五时刻实现的满射。无需另一份十步翻向的起点。
-/

theorem Setup.inner_forced_zero (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) :
    P.innerSum fs σ i true = 0 := by
  apply byContradiction
  intro nz
  have all := P.all_live_of_bad bad
  have hs := all σ
  obtain ⟨a,es,loop,_,pos,_⟩ := P.nonzero_coil hs surface go nz
  obtain ⟨z,hz,⟨y,_,zy,hy⟩,w,_,zw,hw⟩ :=
    P.through_level hs surface go loop (by omega) 8 (by decide) (by decide)
  obtain ⟨bz,_,_,path,_⟩ := P.start_arms hs surface go zy zw (.inr hz) (.inr hy) (.inr hw)
  obtain ⟨dy,z5,_,hy4,_⟩ := P.split_seven_nine hs surface go zy zw hy hz hw
  obtain ⟨u,off,out,uz,zy',yu⟩ := P.inner_triangle surface zy
  have uy := (cut G v).symm yu
  obtain ⟨mu,mz⟩ := P.finite.2 _ _ uz
  have ad : mask c u ≠ (f B).1 := fun h => out (P.owners_along zy.1 ((cut G v).symm uz) h)
  have zB := P.chart.separate ((P.five_color_at hs mz).trans z5)
  have tu : tag (cut G v).edge (lanePin x l) c u ≠ none := by
    intro pin
    have region := P.inner_region all surface go nz zy.1
    exact off ((P.side_locked hs ad mu pin).mpr (region.step (.inr uz) (.inl ad)))
  obtain ⟨j,tj⟩ := Option.ne_none_iff_exists'.mp tu
  apply P.banned_face bad zy.2.1 zy.1 ad tj uy uz ((cut G v).symm zy') bz dy z5 hy4
  by_cases low : dimAt (stamp (P.history σ u))
  · exact .inl low
  right
  obtain ⟨d,_,on',_,dz,yd,_⟩ := P.reset_coil hs surface zy
  have key : selected (P.coilLevel σ z) (P.coilLevel σ y) := .inr ⟨hz,.inl hy⟩
  have band := (P.record_key hs surface go zy key dz yd).1 on'
  have half := ((P.record_key hs surface go zy key uz yu).2 band).mpr off
  have oz := P.open_time hs mz
  have ou := P.open_time hs mu
  have pulse := (P.mid_pulse hs _).mpr half
  have z4 : stamp (P.history σ z) 4 := (oz 4 (by decide)).1.mp zB
  have z6 := (oz.gap 4 (by decide) z4).2
  have z7 := (end_gap oz (P.seam_ends hs zy.1 go mz)).1
  have z5' := (oz.gap 4 (by decide) z4).1
  have pair : P.history σ u 5 = A ∧ P.history σ u 6 = A :=
    pulse.resolve_right (fun h => low (.inl (((ou.marks 3 (by decide)).1).mp h.1)))
  have u5 : ¬ stamp (P.history σ u) 5 := by simp [stamp,pair.1]
  have u6 : ¬ stamp (P.history σ u) 6 := by simp [stamp,pair.2]
  have cv := open_cover ou oz (P.time_ne hs uz) 5 (by decide)
  change (stamp (P.history σ u) 5 ∨ stamp (P.history σ u) 6 ∨ stamp (P.history σ u) 7) ∨
    stamp (P.history σ z) 5 ∨ stamp (P.history σ z) 6 ∨ stamp (P.history σ z) 7 at cv
  have mark : stamp (P.history σ u) 7 := by grind only
  have a0 := (P.ad_two ad σ).resolve_right (fun d =>
    off (iff_of_true ((P.initial_d hs).mpr d) mark))
  have way := path.step (.inr uy) (Or.inl a0)
  obtain ⟨u0,u1⟩ := P.a_first hs a0 way
  exact low_hinge ou oz (P.time_ne hs uz) u0 u1 pair.1 low
    (P.chart.separate ((P.history_ink hs 0 (by decide) z).trans bz)) (.inr z4)

theorem Setup.only_outer (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) :
    P.net fs σ i = 10 * P.outerSum fs σ i := by
  have := P.inner_forced_zero bad surface go
  have := P.integer_balance (P.all_live_of_bad bad σ) surface go true
  omega

end Xinghan.Joint
