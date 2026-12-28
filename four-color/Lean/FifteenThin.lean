import FifteenBarrier
import FifteenSearch

/-!
除独立的三平行边分量外，若有某种标记读数非零，就有每条边最多一点的标记。
证明不需要枚举图，不需要事先给任何一条边指定颜色，也不需要平面性。
-/

namespace Xinghan.Marked

variable {E : Type} {fs l r : List (Star E)} {x y u f g : E} {v : Star E} {L : Nat}

/-- A second occurrence of the same three ports, in any local order. -/
def Twin (v w : Star E) := Hit w v.1 ∧ Hit w v.2.1 ∧ Hit w v.2.2

def NoTheta (fs : List (Star E)) := ∀ l v r, fs = l ++ v::r → ∀ w ∈ l++r, ¬ Twin v w

def Thin (s : List E) (d : E → P) := ∀ e ∈ s, d e ≠ .b

variable [DecidableEq E] {d : E → P}

theorem probe_links (p : Site fs x y u) (q : Probe fs L f g x) (h : Hit (x,y,u) f) :
    Hit (x,y,u) g := by
  rcases q.meet p with ⟨_,a⟩|⟨a,_⟩|⟨a,b⟩
  · exact .inr (.inr a.symm)
  · exact .inr (.inl a.symm)
  rcases h with h|h|h
  · exact False.elim (q.1 h.symm)
  · exact False.elim (a.1 h.symm)
  exact False.elim (b.1 h.symm)

theorem hit_link (n : NoLoop fs) (a : v ∈ fs) (b : Hit v x)
    (q : Probe fs L f g x) (c : Hit v f) : Hit v g := by
  rcases v with ⟨i,j,k⟩
  have p := site_mem n a
  rcases b with b|b|b
  · change x = i at b
    subst i
    exact probe_links p q c
  · change x = j at b
    subst j
    exact (hit_cycle _ _ _ _).mpr (probe_links p.rot q ((hit_cycle _ _ _ _).mp c))
  change x = k at b
  subst k
  rw [hit_cycle,hit_cycle] at c ⊢
  exact probe_links p.rot.rot q c

theorem defect_twin (n : NoLoop fs) (m : Paired fs) (b : NoBridge fs)
    (w : fs = l ++ (x,y,u) :: r) (h : Low fs L d) (a : d x = .b) :
    ∃ z ∈ l ++ r, Twin (x,y,u) z := by
  have k : (x,y,u) ∈ fs := w.symm ▸ List.mem_append_right _ List.mem_cons_self
  have p := site_mem n k
  obtain ⟨z,mem,i,j⟩ := twin_at n m b w (p.start h a)
  have t : z ∈ fs := by
    rw [w]
    exact (List.mem_append.mp mem).elim (List.mem_append_left _)
      (fun q => List.mem_append_right _ (List.mem_cons_of_mem _ q))
  exact ⟨z,mem,hit_link n t i (p.relocate h a) j,i,j⟩

theorem low_clean (n : NoLoop fs) (m : Paired fs) (b : NoBridge fs) (c : NoTheta fs)
    (w : fs = l ++ (x,y,u) :: r) (h : Low fs L d) : d x ≠ .b ∧ d y ≠ .b ∧ d u ≠ .b := by
  have k : (x,y,u) ∈ fs := w.symm ▸ List.mem_append_right _ List.mem_cons_self
  have p := site_mem n k
  have first (t : E → P) (a : Low fs L t) (q : t x = .b) : False := by
    obtain ⟨z,e,g⟩ := defect_twin n m b w a q
    exact c _ _ _ w z e g
  have step (a : distinct (d x) (d y) (d u)) : False := by
    apply first _ (p.transport h a (.b + -d x))
    rw [p.first,addp P.b,← assocp,pn,pz]
  refine ⟨first _ h,fun a => ?_,fun a => ?_⟩
  · obtain ⟨i,j,t⟩ := p.rot.rainbow h a
    exact step ⟨t,i,j⟩
  obtain ⟨i,j,t⟩ := p.rot.rot.rainbow h a
  exact step ⟨j,t,i⟩

theorem low_thin (n : NoLoop fs) (m : Paired fs) (b : NoBridge fs) (c : NoTheta fs)
    (h : Low fs L d) : Thin (names fs) d := by
  have t : ∀ v ∈ fs, d v.1 ≠ .b ∧ d v.2.1 ≠ .b ∧ d v.2.2 ≠ .b := by
    rintro ⟨i,j,k⟩ hv
    obtain ⟨s,t,w⟩ := List.append_of_mem hv
    exact low_clean n m b c w h
  have cover (net : List (Star E)) (s : ∀ v ∈ net, d v.1 ≠ .b ∧ d v.2.1 ≠ .b ∧ d v.2.2 ≠ .b) :
      Thin (edges net) d := by
    induction net with
    | nil => simp [Thin,edges]
    | cons v net ih =>
      obtain ⟨a,i,j⟩ := s v List.mem_cons_self
      have t' := ih (fun w m => s w (List.mem_cons_of_mem _ m))
      intro x hx
      simp only [edges,List.mem_cons] at hx
      rcases hx with rfl|rfl|rfl|k
      · exact a
      · exact i
      · exact j
      exact t' _ k
  intro e he
  exact cover fs t e ((mem_dedup _ _).mp he)

theorem thin_iff (n : NoLoop fs) (m : Paired fs) (b : NoBridge fs) (c : NoTheta fs) :
    (∃ d, Thin (names fs) d ∧ score fs d = 1) ↔ ∃ t, Proper fs t := by
  rw [← marked_iff _ (names_nodup fs) _ (names_cover fs)]
  constructor
  · rintro ⟨d,_,h⟩
    exact ⟨d,by change score fs d ≠ 0; rw [h]; exact one_nz⟩
  rintro ⟨d,h⟩
  obtain ⟨t,g⟩ := minimize (fs := fs) 1 (d := d) h
  exact ⟨t,low_thin n m b c g,(bit_ne (Z_bit _ (names_nodup fs) _ (names_cover fs) _)).mp g.1⟩

end Xinghan.Marked
