import FifteenTripleShift

/-!
两组三端口只能通过指定的三根线相连。逐块消去内部的标记，用两份记录和真正的三条共用外边重建整张图的读数。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

open Mode

structure Join (s t : List E) (f g : List (Star E)) (v : Star E) : Prop where
  left : Patch s f v
  right : Patch t g v
  apart : ∀ e ∈ s, e ∉ t

omit [DecidableEq E] in
theorem Join.clean (p : Join s t f g v) : (s ++ t ++ legs v).Nodup := by
  simp only [List.append_assoc]
  refine List.nodup_append.mpr ⟨p.left.nodup,p.right.clean,?_⟩
  rintro x h y j rfl
  rcases List.mem_append.mp j with u|u
  · exact p.apart x h u
  exact p.left.outside u h

theorem Join.order (p : Join s t f g v) :
    (names (f++g)).Perm (s ++ t ++ legs v) := by
  apply (List.perm_ext_iff_of_nodup (names_nodup _) p.clean).mpr
  intro e
  have left := p.left.names_iff e
  have right := p.right.names_iff e
  simp only [names,mem_dedup] at left right
  simp only [names,mem_dedup,edges_append,List.mem_append,left,right]
  grind

theorem Join.first (p : Join s t f g v) (d : E → P) :
    part s (test (f++g)) d = fun c => response v (summary s f v d) c * test g c := by
  have eq : test (f++g) = fun c => test g c * test f c :=
    funext fun u => (test_append _ _ u).trans (prodQ _ _)
  funext u
  rw [eq,pull,formula p.left,prodQ]
  intro k
  apply p.right.test_on
  intro x hx
  have e : x ∉ s := by
    rcases List.mem_append.mp hx with m|m
    · exact fun j => p.apart x j m
    exact p.left.outside m
  simp [mix,e]

theorem exterior (p : Patch t g v) (m : Mode) (u k : E → P) :
    response v m (mix t k u) = response v m u := by
  have a : v.1 ∉ t := p.outside (by simp [legs])
  have r : v.2.1 ∉ t := p.outside (by simp [legs])
  have w : v.2.2 ∉ t := p.outside (by simp [legs])
  simp only [response,gate,mix,ite_eq_right a,ite_eq_right r,ite_eq_right w]

theorem together (p : Join s t f g v) (d : E → P) :
    part (s++t) (test (f++g)) d =
      response v (both (summary s f v d) (summary t g v d)) := by
  rw [nested,p.first]
  funext u
  rw [pull _ _ _ _ _ (exterior p.right _ u), formula p.right,combined]

theorem glue (p : Join s t f g v) (d : E → P) :
    score (f++g) d = trace3 (both (adjustment v d)
      (both (summary s f v d) (summary t g v d))) := by
  rw [score,Z,Twig.read_perm p.order,decompose,together p,observe p.left.separate]

theorem glue_live (p : Join s t f g v) {r j u w : P}
    (l : summary s f v d = live r j) (k : summary t g v d = live u w) :
    score (f++g) d =
    if d v.1+(d v.2.1+d v.2.2) + (r+u)=.z ∧
        d v.2.1 + -d v.2.2 + (j+w)≠.z then 1 else 0 := by
  rw [glue p,l,k,adjustment,adjust,both,both,traced]

end Xinghan.Marked.Triple
