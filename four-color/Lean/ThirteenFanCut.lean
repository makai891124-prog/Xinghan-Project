import Cross

/-! 收缩一侧的路。保留另一侧整条路，第三条路在第一次进入收缩集时抵达新端点。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut Folded Minor Planar)
open Xinghan.Kempe (Walk)
variable {V : Type} {G H : Graph V} {U T S : V → Prop}
variable {a w b d e h j u z v y : V}

theorem keep_road (walk : Walk G.edge U a b) (away : ∀ y, U y → y ≠ v)
    (keep : ∀ y z, U y → U z → G.edge y z → H.edge y z) :
    Walk (cut H v).edge U a b := by
  induction walk with
  | start m => exact .start m
  | step h e m ih =>
    exact ih.step (.inl ⟨keep _ _ h.ends m (Reduction.undirect e),
      away _ h.ends,away _ m⟩) m

theorem hit_fold (fold : Folded G H S d) (outside : ¬ S w)
    (m : T d) (path : Walk G.edge T w y) :
    Walk H.edge T w d ∨ (¬ S y ∧ Walk H.edge T w y) := by
  induction path with
  | start k => exact .inr ⟨outside,.start k⟩
  | @step i j _ e hj ih =>
    rcases ih with done|⟨off,l⟩
    · exact .inl done
    have edge := Reduction.undirect e
    by_cases on : S j
    · exact .inl (l.step (.inr (fold.front _ _ on off (G.symm edge))) m)
    exact .inr ⟨on,l.step (.inl (fold.outer _ _ off on edge)) hj⟩

/-- 三条连续辐条 a,w,b。d 至 e 是从 a 侧回到 b 侧的另一段。
若 a,b 能相通，w,d 也能相通，且两类路互斥，就违反平面性。 -/
theorem fan_cut (pl : Planar G) (va : G.edge v a) (vw : G.edge v w) (vb : G.edge v b)
    (vd : G.edge v d) (aw : G.edge a w) (wb : G.edge w b) (ad : G.edge a d)
    (be : G.edge b e) (ab : a ≠ b)
    (off : ∀ y, U y → y ≠ v) (ext : ∀ y, T y → y ≠ v)
    (disj : ∀ y, U y → T y → False)
    (first : Walk G.edge U a b) (last : Walk G.edge T w d)
    (rest : Walk G.edge (fun y => T y ∧ y ≠ w) d e) : False := by
  obtain ⟨H,S,k,se,sub⟩ := Reduction.fold_walk rest
  have sv : ¬ S v := fun h => ext _ (sub _ h).1 rfl
  have sa : ¬ S a := fun h => disj _ first.begins (sub _ h).1
  have sb : ¬ S b := fun h => disj _ first.ends (sub _ h).1
  have sw : ¬ S w := fun h => (sub _ h).2 rfl
  have left := keep_road (H := H) first off
    (fun i j hi hj edge => k.outer i j (fun h => disj _ hi (sub _ h).1)
      (fun h => disj _ hj (sub _ h).1) edge)
  have through := (hit_fold k sw last.ends last).resolve_right (fun m => m.1 k.root)
  have right := keep_road (H := H) through ext (fun _ _ _ _ h => h)
  have wd : w ≠ d := fun e => sw (e.symm ▸ k.root)
  exact Reduction.four_noncrossing (Reduction.planarMinor pl k.minor)
    (k.outer _ _ sv sa va) (k.outer _ _ sv sw vw) (k.outer _ _ sv sb vb)
    (H.symm (k.front _ _ k.root sv (G.symm vd))) (k.outer _ _ sa sw aw)
    (k.outer _ _ sw sb wb) (H.symm (k.front _ _ se sb (G.symm be)))
    (k.front _ _ k.root sa (G.symm ad)) ab wd ⟨U,T,left,right,disj⟩

end Xinghan.Joint
