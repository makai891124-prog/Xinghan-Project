import FifteenRibbonProduct

/-!
所有代表都固定后，最后恰有一个有效赋值，权重非零。依次消去每一组就得到全部乘积是否非零的充要条件。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

omit [DecidableEq E] in
theorem nz_weight (s : List E) (d b : E → P) : weight s d b ≠ 0 := by
  rw [weight_eq]
  exact exp_nz _

theorem pinned (m : Matching fs M) (g : Realizes fs M b)
    (h : Clean fs M L) (p : Spans fs M L) (d : E → P) :
    value fs M L b d=weight (names fs) d b := by
  let f := row fs M L b
  have c : (fun t => weight (names fs) d t * f t) = fun t =>
      weight (names fs) d b * f t := by
    funext t
    by_cases u : f t=0
    · rw [u,mul0,mul0]
    obtain ⟨k,a⟩ := info g u
    have v : ∀ e ∈ names fs, b e=t e := by
      intro e i
      by_cases n : e∈M
      · exact (g.2 e n).trans (k.2 e n).symm
      obtain ⟨x,j,r⟩ := p e ⟨i,n⟩
      exact component_agree g k r (a x j)
    rw [weight_congr _ d v]
  have one : read (names fs) f bare=1 := pin_read (support m h) (pins p) g.1
  change read (names fs) f d=_
  rw [←read_weight _ (names_nodup fs),c,read_scale,one,mul1]

theorem rearrange (a : Roots fs M ((x::T)++L)) : Roots fs M (T++(x::L)) := by
  have e (v : E) : v ∈ T++x::L ↔ v ∈ (x::T)++L := by
    simp only [List.mem_append,List.mem_cons]
    exact ⟨fun t => t.elim (fun j => .inl (.inr j))
      (fun i => i.elim (fun j => .inl (.inl j)) Or.inr),fun t =>
        t.elim (fun i => i.elim (fun j => .inr (.inl j)) Or.inl) (fun i => .inr (.inr i))⟩
  refine ⟨fun v t => a.actual _ ((e v).mp t),
    fun v t u h => a.apart _ ((e v).mp t) _ ((e u).mp h),?_,?_⟩
  · have p : ((x::T)++L).Perm (T++x::L) := by
      rw [List.cons_append]
      exact List.perm_middle.symm
    exact p.nodup_iff.mp a.simple
  intro y k
  obtain ⟨v,j,z⟩ := a.full y k
  exact ⟨v,(e v).mpr j,z⟩

theorem separate (a : Roots fs M ((x::T)++L)) :
    Active fs M x ∧ Clear fs M x L := by
  have t : x∈(x::T)++L := List.mem_cons_self
  refine ⟨a.actual x t,?_⟩
  intro y u e
  have z := a.apart x t y (List.mem_append_right _ u) e
  have b := (List.nodup_cons.mp (show (x::(T++L)).Nodup from a.simple)).1
  exact b (z.symm ▸ List.mem_append_right T u)

theorem complete (m : Matching fs M) (g : Realizes fs M b)
    (a : Roots fs M (T++L)) (d : E → P) :
    value fs M L b d≠0 ↔ ∀ x ∈ T, balance fs M x b d≠.z := by
  induction T generalizing L with
  | nil =>
    change Roots fs M L at a
    rw [pinned m g a.actual a.full]
    exact iff_of_true (nz_weight _ _ _) (by simp)
  | cons x T ih =>
    obtain ⟨u,v⟩ := separate a
    rw [factor_live m g u v,ih (rearrange a),List.forall_mem_cons]

end Xinghan.Marked.Ribbon
