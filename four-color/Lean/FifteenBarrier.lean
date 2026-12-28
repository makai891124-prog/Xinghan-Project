import FifteenProbe

/-!
用原网的一条偶度子图作第二层控制。只保留可共同迁移到的边。
除两条差异边再次相遇的端点外，删选后的奇偶性不会改变。
-/

namespace Xinghan.Marked

open Classical
variable {E : Type} {fs l r : List (Star E)} {x y u f g : E} {v : Star E} {L : Nat}

def foldX (p : E → Bool) : List E → Bool
  | [] => false
  | x::s => xor (p x) (foldX p s)

theorem fold_append (p : E → Bool) (s t : List E) :
    foldX p (s++t) = xor (foldX p s) (foldX p t) := by
  induction s with
  | nil => simp [foldX]
  | cons x s ih => simp only [List.cons_append,foldX,ih,Bool.xor_assoc]

theorem fold_perm (p : E → Bool) {s t : List E} (h : s.Perm t) :
    foldX p s = foldX p t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [foldX,foldX,ih]
  | swap a b t =>
    simp only [foldX,← Bool.xor_assoc]
    rw [Bool.xor_comm (p b) (p a)]
  | trans _ _ l r => exact l.trans r

theorem paired_even (g : Paired fs) (p : E → Bool) : foldX p (edges fs) = false := by
  obtain ⟨t,_,h⟩ := g
  rw [fold_perm p h,fold_append,Bool.xor_self]

def localX (p : E → Bool) (v : Star E) := xor (xor (p v.1) (p v.2.1)) (p v.2.2)

theorem local_rot (p : E → Bool) (x y u : E) : localX p (x,y,u) = localX p (y,u,x) := by
  simp only [localX,Bool.xor_assoc]
  exact Bool.xor_comm _ _ |>.trans (Bool.xor_assoc _ _ _)

theorem local_cons (p : E → Bool) (v : Star E) (s : List (Star E)) :
    foldX p (edges (v::s)) = xor (localX p v) (foldX p (edges s)) := by
  obtain ⟨a,b,c⟩ := v
  simp only [edges,foldX,localX,Bool.xor_assoc]

theorem edges_append (l r : List (Star E)) : edges (l++r) = edges l ++ edges r := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.cons_append,edges,ih,edges]; rfl

theorem even_fold {p : E → Bool} (h : EvenAt fs p) : foldX p (edges fs) = false := by
  induction fs with
  | nil => rfl
  | cons v fs ih =>
    have t : localX p v = false := h v List.mem_cons_self
    rw [local_cons,t,ih (fun w m => h w (List.mem_cons_of_mem _ m))]
    rfl

theorem other_end (g : Paired (l ++ v :: r)) (p : E → Bool) (h : localX p v = true) :
    ∃ w ∈ l++r, localX p w = true := by
  apply Classical.byContradiction
  intro no
  have all : EvenAt (l++r) p := by
    intro w hw
    change localX p w = false
    cases e : localX p w
    · rfl
    exact False.elim (no ⟨w,hw,e⟩)
  have a := even_fold (fs := l) (p := p) (fun w m => all w (List.mem_append_left _ m))
  have b := even_fold (fs := r) (p := p) (fun w m => all w (List.mem_append_right _ m))
  have t := paired_even g p
  rw [edges_append,fold_append,a,local_cons,b,h] at t
  cases t

variable [DecidableEq E]

noncomputable def keep (fs : List (Star E)) (L : Nat) (f g : E) (p : E → Bool) (x : E) :=
  if Probe fs L f g x then p x else false

theorem probe_front (s : Site fs x y u) {p : E → Bool} (k : localX p (x,y,u) = false)
    (h : Probe fs L f g x) (a : localX (keep fs L f g p) (x,y,u) = true) :
    Hit (x,y,u) f ∧ Hit (x,y,u) g := by
  rcases h.meet s with ⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  · exact ⟨.inr (.inl j.symm),.inr (.inr l.symm)⟩
  · exact ⟨.inr (.inr l.symm),.inr (.inl j.symm)⟩
  simp only [localX,keep,ite_eq_left h,ite_eq_left j,ite_eq_left l] at a
  simp only [localX] at k
  rw [a] at k
  cases k

theorem boundary_probe (s : Site fs x y u) {p : E → Bool} (k : localX p (x,y,u) = false)
    (a : localX (keep fs L f g p) (x,y,u) = true) :
    Hit (x,y,u) f ∧ Hit (x,y,u) g := by
  by_cases b : Probe fs L f g x
  · exact probe_front s k b a
  by_cases c : Probe fs L f g y
  · rw [local_rot] at k a
    rw [hit_cycle,hit_cycle x y u g]
    exact probe_front s.rot k c a
  by_cases d : Probe fs L f g u
  · rw [local_rot,local_rot] at k a
    rw [hit_cycle,hit_cycle x y u g,hit_cycle y u x f,hit_cycle y u x g]
    exact probe_front s.rot.rot k d a
  simp [localX,keep,b,c,d] at a

theorem twin_at (n : NoLoop fs) (m : Paired fs) (b : NoBridge fs)
    (w : fs = l ++ (x,y,u) :: r) (h : Probe fs L y u x) :
    ∃ z ∈ l ++ r, Hit z y ∧ Hit z u := by
  subst fs
  have site := site_mem n (List.mem_append_right l (List.mem_cons_self (a := (x,y,u)) (l := r)))
  obtain ⟨p,k,t⟩ := b x site.2.2.2.1
  have a : localX (keep (l++(x,y,u)::r) L y u p) (x,y,u) = true := by
    have i : ¬ Probe (l++(x,y,u)::r) L y u y := fun q => q.1 rfl
    have j : ¬ Probe (l++(x,y,u)::r) L y u u := fun q => q.2.1 rfl
    simp [localX,keep,h,i,j,t]
  obtain ⟨⟨d,e,j⟩,mem,o⟩ := other_end m _ a
  have mem' : (d,e,j) ∈ l ++ (x,y,u)::r := (List.mem_append.mp mem).elim
    (List.mem_append_left _) (fun z => List.mem_append_right _ (List.mem_cons_of_mem _ z))
  exact ⟨_,mem,boundary_probe (site_mem n mem') (k _ mem') o⟩

end Xinghan.Marked
