import FifteenTwigOrder

/-!
辅助图按给定的圆盘顺序各列一次边。交换两个圆盘至多把其中一条边的两端对调。
-/
namespace Xinghan.Marked.Twig

open Q

variable {S : Type} {g : S → S → Bool} {x y z p q : S} {t v s r : List S}

def fan (x : S) : List S → Row S
  | [],_ => 1
  | y::l,c => (exp (c x) + exp (c y)) * fan x l c

theorem factor_out (x : S) (s : List S) (l : List (List S)) (c : S → P) :
    gates (surround x (tips s) l) c = fan x s c * gates l c := by
  induction s with
  | nil => exact (one_mul _).symm
  | cons y s ih =>
    change gates ([x,y]::surround x (tips s) l) c = _
    rw [gates,wire,wire,wire,add0,ih,fan,massoc]

theorem factor_edges (g : S → S → Bool) (x : S) (s : List S) (c : S → P) :
    gates (edges g (x::s)) c = fan x (near g x s) c * gates (edges g s) c :=
  factor_out ..

theorem swap_prod (a b c : Q) : a*(b*c) = b*(a*c) := by
  rw [← massoc,prodQ a,massoc]

theorem fan_perm (p : t.Perm s) (x : S) (c : S → P) : fan x t c = fan x s c := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [fan,fan,ih]
  | swap => simp only [fan]; exact swap_prod ..
  | trans _ _ a b => exact a.trans b

theorem size_perm (h : Simple g) (p : t.Perm s) :
    (edges g t).length = (edges g s).length := by
  induction p with
  | nil => rfl
  | cons x e ih => rw [edges_len,edges_len,near_perm _ _ e,ih]
  | swap x y s =>
    simp only [edges_len]
    by_cases e : g x y
    · rw [near_pos e,near_pos (h.rev e),List.length_cons,List.length_cons]
      omega
    rw [near_neg e,near_neg (fun k => e (h.rev k))]
    omega
  | trans _ _ a b => exact a.trans b

theorem product_perm (h : Simple g) (p : t.Perm s) (c : S → P) :
    gates (edges g t) c = gates (edges g s) c := by
  induction p with
  | nil => rfl
  | cons x e ih => rw [factor_edges,factor_edges,near,near,fan_perm (e.filter (g x)),ih]
  | swap x y s =>
    simp only [factor_edges]
    by_cases e : g x y
    · rw [near_pos e,near_pos (h.rev e),fan,fan,plusQ (exp (c y)),massoc,massoc,
        swap_prod (fan y _ _)]
    rw [near_neg e,near_neg (fun k => e (h.rev k)),swap_prod]
  | trans _ _ a b => exact a.trans b

variable [DecidableEq S] {d : S → Nat}

theorem transport (h : Simple g) (p : t.Perm s) (o : LiveFilm t (edges g t) d) :
    LiveFilm s (edges g s) d := by
  obtain ⟨n,_,k,l⟩ := o
  refine ⟨p.nodup n,edges_used _ _,?_,?_⟩
  · rw [degreeZero,← weight_perm p,← size_perm h p,← p.length_eq]
    exact k
  rw [doubled,← read_perm p,← show gates (edges g t) = gates (edges g s)
    from funext (product_perm h p)]
  exact l

end Xinghan.Marked.Twig
