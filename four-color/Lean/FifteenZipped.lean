import FifteenUniform

/-!
指定插入两端的真实边名。旧端口允许改名，两个新三价点共用同一条新边。
旧图的同一份赋值同时决定新图的全体端口。几何上还需两段能放在同一个局部圆盘中。
-/

namespace Xinghan.Marked
open Q

variable {E F S : Type}

/-- Each old port is inherited through parent. The two halves of the first old
arc are a,d. The two halves of the second are b,c. The new rung is z. -/
structure ZipPatch (fs : List (Star E)) (u v : E) (out : List (Star F)) where
  z : F
  parent : F → E
  port : ∀ w ∈ out,
    (w.1 ≠ z ∧ w.2.1 ≠ z ∧ w.2.2 ≠ z ∧
      (parent w.1,parent w.2.1,parent w.2.2) ∈ fs) ∨
    (w.1 = z ∧ w.2.1 ≠ z ∧ w.2.2 ≠ z ∧
      ((parent w.2.1 = u ∧ parent w.2.2 = v) ∨
       (parent w.2.1 = v ∧ parent w.2.2 = u)))

variable {fs : List (Star E)} {out : List (Star F)} {u v : E}

def ZipPatch.extend [DecidableEq F] (p : ZipPatch fs u v out) (f : E → List S) (e : F) :=
  if e = p.z then f u ++ f v else f (p.parent e)

theorem add_join {a b : Q} (x : a ≠ 0) (y : b ≠ 0) (z : a+b ≠ 0) :
    a+b ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a+b+a+b = 0 :=
  ⟨z,x,y,by rw [assocQ,doubleQ]⟩

variable [DecidableEq F] [DecidableEq S]
  {f : E → List S} {s : List S} {d : S → Nat} {ls : List (List S)}

theorem ZipPatch.conservation (p : ZipPatch fs u v out) (k : fits fs f ls = true)
    (hu : u ∈ edges fs) (hv : v ∈ edges fs)
    {w : S → P} (h : gates ((f u ++ f v)::ls) w ≠ 0) :
    allThree out (fun i => wire (p.extend f i) w) := by
  rw [gates,wire_join] at h
  have g : gates ls w ≠ 0 := by intro r; apply h; rw [r,mul0]
  have y : wire (f u) w + wire (f v) w ≠ 0 := by intro r; apply h; rw [r,zero_mul]
  have t := fits_colors k g
  have ok (i : E) (e : i ∈ edges fs) : wire (f i) w ≠ 0 := by
    clear k hu hv p
    induction fs with
    | nil => cases e
    | cons r fs ih =>
      obtain ⟨a,b,c⟩ := r
      obtain ⟨x,z,v,_⟩ := t _ List.mem_cons_self
      simp only [edges,List.mem_cons] at e
      rcases e with rfl|rfl|rfl|e
      · exact x
      · exact z
      · exact v
      exact ih (fun j m => t _ (List.mem_cons_of_mem _ m)) e
  intro i e
  rcases p.port i e with ⟨x,z,b,m⟩|⟨x,z,b,m⟩
  · simp only [ZipPatch.extend,ite_eq_right x,ite_eq_right z,ite_eq_right b]
    exact t _ m
  simp only [ZipPatch.extend,ite_eq_left x,ite_eq_right z,ite_eq_right b,wire_join]
  rcases m with ⟨a,r⟩|⟨a,r⟩
  · rw [a,r]; exact add_join (ok u hu) (ok v hv) y
  rw [a,r,plusQ]
  rw [plusQ] at y
  exact add_join (ok v hv) (ok u hu) y

theorem ZipPatch.color (p : ZipPatch fs u v out) (k : fits fs f ls = true)
    (hu : u ∈ edges fs) (hv : v ∈ edges fs) (h : LiveFilm s ((f u ++ f v)::ls) d) :
    ∃ c, Proper out c := by
  obtain ⟨w,e⟩ := nonzero_gates s ((f u ++ f v)::ls) d
    (by rw [h.2.2.2]; exact one_nz)
  refine ⟨fun i => unpack (wire (p.extend f i) w),?_⟩
  intro i m
  obtain ⟨a,b,c,t⟩ := p.conservation k hu hv e i m
  simp only [passes,exp_unpack a,exp_unpack b,exp_unpack c,t]

omit [DecidableEq S] in
theorem dodeca_zip {i j : Nat} (a : i < 30) (b : j < 30) (ne : i ≠ j)
    (p : ZipPatch dodecaNet i j out) :
    ∃ r ∈ sixMaps, orientedMap r = true ∧
      LiveFilm fourCups ((sixLabel r i ++ sixLabel r j)::fiveRows) twoOnD ∧ ∃ c, Proper out c := by
  obtain ⟨r,m,k,g,o⟩ := any_two_edges i j a b ne
  have u : i ∈ edges dodecaNet := of_decide_eq_true (List.all_eq_true.mp thirty_ports i (List.mem_range.mpr a))
  have v : j ∈ edges dodecaNet := of_decide_eq_true (List.all_eq_true.mp thirty_ports j (List.mem_range.mpr b))
  exact ⟨r,m,k,o.1,p.color g u v o.1⟩

end Xinghan.Marked
