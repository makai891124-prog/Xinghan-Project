import FifteenTwigSolve
import FifteenTwigProduct

/-!
最大度不超过三的简单辅助图有非零读数，当且仅当没有四个两两相邻的圆盘。
存在方向还给出总次数、各处上限和目标系数。可另用 fits 核对边界。
-/
namespace Xinghan.Marked.Twig

open Q

variable {S : Type} {g : S → S → Bool} {x y z p q : S} {t v s r : List S}

theorem fan_diff (c : S → P) (i : y ∈ t) (n : fan x t c ≠ 0) : c x ≠ c y := by
  induction t with
  | nil => contradiction
  | cons a t ih =>
    rw [fan] at n
    rcases List.mem_cons.mp i with rfl|j
    · intro r
      rw [r,doubleQ,zero_mul] at n
      exact n rfl
    exact ih j (fun k => n (by rw [k,mul0]))

theorem adjacent (h : Simple g) {c : S → P} (n : gates (edges g s) c ≠ 0)
    (i : x ∈ s) (j : y ∈ s) (e : g x y) : c x ≠ c y := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rw [factor_edges] at n
    have f : fan a (near g a s) c ≠ 0 := fun k => n (by rw [k,zero_mul])
    rcases List.mem_cons.mp i with rfl|it
    · have jy := (List.mem_cons.mp j).resolve_left (Ne.symm (h.diff e))
      exact fan_diff c (near_mem.mpr ⟨jy,e⟩) f
    rcases List.mem_cons.mp j with rfl|jt
    · exact Ne.symm (fan_diff c (near_mem.mpr ⟨it,h.rev e⟩) f)
    exact ih (fun k => n (by rw [k,mul0])) it jt

theorem four_impossible (u v c d : P) (q : [u,v,c,d].Nodup) : False := by
  have all : [u,v,c,d] ⊆ [P.z,P.a,P.b] := by
    intro i _
    cases i <;> simp
  have l := q.length_le_of_subset all
  contradiction

theorem no_clique (h : Simple g) {c : S → P} (n : gates (edges g s) c ≠ 0) :
    Clear g s := by
  intro a i b j d k e l ab ad ae bd be de
  apply four_impossible (c a) (c b) (c d) (c e)
  simp [adjacent h n i j ab,adjacent h n i k ad,adjacent h n i l ae,
    adjacent h n j k bd,adjacent h n j l be,adjacent h n k l de]

variable [DecidableEq S]

theorem possible (h : Simple g) (n : s.Nodup) (thin : Thin g s) (clear : Clear g s) :
    ∃ d, LiveFilm s (edges g s) d ∧ (∀ i ∈ s, d i ≤ 2) ∧
      coefficient s (edges g s) d = 1 := by
  obtain ⟨t,p,d,o,b⟩ := build h n thin clear
  have l := transport h p o
  refine ⟨d,l,fun i j => b _ (p.symm.subset j),?_⟩
  rw [← closed_coefficient s n _ l.2.1 d l.2.2.1]
  exact l.2.2.2

theorem criterion (h : Simple g) (n : s.Nodup) (thin : Thin g s) :
    (∃ d, doubled s (edges g s) d ≠ 0) ↔ Clear g s := by
  constructor
  · rintro ⟨d,e⟩
    obtain ⟨_,k⟩ := nonzero_gates _ _ _ e
    exact no_clique h k
  intro clear
  obtain ⟨d,l,_⟩ := possible h n thin clear
  exact ⟨d,by rw [l.2.2.2]; exact one_nz⟩

theorem marked_certificate {E : Type} {fs : List (Star E)} {label : E → List S}
    (h : Simple g) (n : s.Nodup) (thin : Thin g s) (clear : Clear g s)
    (k : fits fs label (edges g s) = true) :
    (∃ d, (∀ i ∈ s, d i ≤ 2) ∧ degreeZero s (edges g s) d ∧
      doubled s (edges g s) d = 1) ∧ ∃ b, Proper fs b := by
  obtain ⟨d,l,m,_⟩ := possible h n thin clear
  obtain ⟨c,e⟩ := nonzero_gates _ _ d (by rw [l.2.2.2]; exact one_nz)
  exact ⟨⟨d,m,l.2.2⟩,_,fits_proper k e⟩

end Xinghan.Marked.Twig
