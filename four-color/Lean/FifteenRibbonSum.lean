import FifteenRibbonMatching

/-!
将所有匹配的判据异或，恰好是未经汇总的带点回返读数。整个公式只使用一个图与一份点表。将单次读数存在性还原为余图无奇闭路的匹配存在性。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

theorem linear (s T : List E) (f : List E → Row E) (d : E → P) :
    read s (fun b => addOver T (fun M => f M b)) d =
      addOver T (fun M => read s (f M) d) := by
  induction T generalizing f with
  | nil => rfl
  | cons x T ih =>
    simp only [addOver,read_add]
    rw [ih f,ih (fun M => f (x::M))]

def Contributes (fs : List (Star E)) (M : List E) (d : E → P) :=
  Matching fs M ∧ Even fs M ∧
    ∃ L, Roots fs M L ∧ ∀ x ∈ L, net fs M x d≠.z

theorem mark_rule (fs : List (Star E)) (M : List E) (d : E → P) :
    read (names fs) (part fs M) d=1 ↔ Contributes fs M d := by
  constructor
  · intro k
    by_cases m : Matching fs M
    · rw [valid_part m] at k
      have e : Needle.pool (score fs) M d=1 := (exact_pool m.1 d).trans k
      obtain ⟨L,a⟩ := has_roots fs M
      have c := (criterion m a d).mp e
      exact ⟨m,c.1,L,a,c.2⟩
    rw [invalid_part m,read_zero] at k
    exact False.elim (one_nz k.symm)
  rintro ⟨m,u,L,a,t⟩
  rw [valid_part m]
  exact (exact_pool m.1 d).symm.trans ((criterion m a d).mpr ⟨u,t⟩)

noncomputable def flag (fs : List (Star E)) (M : List E) (d : E → P) : Q := by
  classical
  exact if Contributes fs M d then 1 else 0

theorem value_flag (fs : List (Star E)) (M : List E) (d : E → P) :
    read (names fs) (part fs M) d=flag fs M d := by
  classical
  have h : Bit (read (names fs) (part fs M) d) := by
    by_cases m : Matching fs M
    · rw [valid_part m]
      change Bit (partialRead fs M d)
      rw [←exact_pool m.1]
      exact pooled_bit fs M d
    rw [invalid_part m,read_zero]
    exact .inl rfl
  rw [flag]
  split
  · exact (mark_rule ..).mpr ‹_›
  rename_i t
  exact Classical.byContradiction (fun e => t ((mark_rule ..).mp ((bit_ne h).mp e)))

theorem parity (fs : List (Star E)) (d : E → P) :
    score fs d=addOver (names fs) (fun M => flag fs M d) := by
  have t : (fun M => flag fs M d)=(fun M => read (names fs) (part fs M) d) :=
    funext (fun M => (value_flag fs M d).symm)
  rw [t,←linear]
  simp only [unique_part]
  rfl

theorem all_dark (h : ∀ M, Matching fs M → ¬Even fs M) (d : E → P) : score fs d=0 := by
  classical
  rw [parity]
  apply vanish
  intro M _
  exact ite_eq_right (show ¬Contributes fs M d from fun t => h _ t.1 t.2.1)

theorem bridge (fs : List (Star E)) :
    (∃ d, score fs d=1) ↔ ∃ M, Matching fs M ∧ Even fs M := by
  constructor
  · rintro ⟨d,t⟩
    apply Classical.byContradiction
    intro u
    exact one_nz (t.symm.trans (all_dark (fun M m e => u ⟨M,m,e⟩) d))
  rintro ⟨M,m,e⟩
  obtain ⟨L,a⟩ := has_roots fs M
  exact ⟨_,(solve m a e).1⟩

end Xinghan.Marked.Ribbon
