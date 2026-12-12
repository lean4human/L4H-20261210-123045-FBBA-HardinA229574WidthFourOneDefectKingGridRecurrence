-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.KingDefects.HardinA229574

open D5.S3.StatisticalMechanics.Potts.KingDefects

private def hardinA229574EdgeEquiv (n k : ℕ) :
    HardinA229574Edge n k ≃ KingGrid.Edge n k where
  toFun
    | .horizontal i j => .H i j
    | .vertical i j => .V i j
    | .diagonal i j => .D i j
    | .antidiagonal i j => .A i j
  invFun
    | .H i j => .horizontal i j
    | .V i j => .vertical i j
    | .D i j => .diagonal i j
    | .A i j => .antidiagonal i j
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

private theorem hardinA229574Mono_iff {n k : ℕ} (f : Fin n × Fin k → Fin 4)
    (e : HardinA229574Edge n k) :
    hardinA229574Mono f e ↔ KingGrid.mono f (hardinA229574EdgeEquiv n k e) := by
  cases e <;> rfl

private theorem hardinA229574OneDefect_iff {n k : ℕ} (f : Fin n × Fin k → Fin 4) :
    hardinA229574OneDefect f ↔ KingGrid.OneDefect f := by
  rw [KingGrid.oneDefect_iff]
  let E := hardinA229574EdgeEquiv n k
  change (∃! e, hardinA229574Mono f e) ↔ (∃! e, KingGrid.mono f e)
  constructor
  · rintro ⟨e, he, huniq⟩
    refine ⟨E e, (hardinA229574Mono_iff f e).mp he, ?_⟩
    intro d hd
    have hd' : KingGrid.mono f (E (E.symm d)) := by
      simpa only [E.apply_symm_apply] using hd
    have h : E.symm d = e := huniq _ ((hardinA229574Mono_iff f (E.symm d)).mpr hd')
    simpa only [E.apply_symm_apply] using congrArg (fun x => E x) h
  · rintro ⟨e, he, huniq⟩
    refine ⟨E.symm e, (hardinA229574Mono_iff f (E.symm e)).mpr ?_, ?_⟩
    · change KingGrid.mono f (E (E.symm e))
      simpa only [E.apply_symm_apply] using he
    · intro d hd
      have h : E d = e := huniq _ ((hardinA229574Mono_iff f d).mp hd)
      simpa only [E.symm_apply_apply] using congrArg (fun x => E.symm x) h

private theorem hardinA229574Count_eq (n k : ℕ) :
    hardinA229574Count n k = KingGrid.T n k := by
  classical
  unfold hardinA229574Count KingGrid.T
  apply congrArg (fun s : Finset (Fin n × Fin k → Fin 4) => s.card)
  apply Finset.ext
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hNormal : hardinA229574RowMajor f ↔ KingGrid.normal f := Iff.rfl
  exact and_congr (hardinA229574OneDefect_iff f) hNormal

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  simpa only [hardinA229574Count_eq] using HardinA229574.result n hn
