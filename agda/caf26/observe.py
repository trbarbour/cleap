"""Replay the CAF26 window. See REPORT-CAF26 for the selection and units."""
from collections import defaultdict
from datetime import datetime
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent


def seconds(text):
    return int(datetime.fromisoformat(text).timestamp())


class Job(NamedTuple):
    run: str
    origin: int
    id: str
    name: str
    ready: int
    start: int
    end: int

    @property
    def work(self):
        return self.end - self.start

    @property
    def wait(self):
        return self.start - self.ready


def read():
    runs = defaultdict(list)
    for line in (HERE / 'jobs.tsv').read_text().splitlines():
        r, t, j, name, a, b, c = line.split('\t')
        job = Job(r, seconds(t), j, name, seconds(a), seconds(b), seconds(c))
        assert job.origin <= job.ready <= job.start <= job.end
        runs[r].append(job)
    assert len(runs) == 46
    return runs


def agda(j):
    return j.name.startswith('agda')


def lean(j):
    return j.name in ('build', 'shadow build', 'audit', 'imports') or j.name.startswith('self-test')


def overlap(jobs, others):
    others = tuple(others)
    return any(max(a.start, b.start) < min(a.end, b.end) for a in jobs for b in others)


def measures(runs):
    for run, jobs in sorted(runs.items()):
        ours = list(filter(agda, jobs))
        if not ours:
            continue
        other = [j for r, js in runs.items() if r != run for j in js]
        peers = ('A' if overlap(ours, filter(agda, other)) else '-') + ('L' if overlap(ours, filter(lean, other)) else '-')
        studies = [j for j in ours if j.name.startswith('agda (studies')]
        roots = [j for j in ours if j.name.startswith('agda-roots')]
        assert (len(studies), len(roots)) in ((14, 3), (17, 4))
        assert len(ours) == len(studies) + len(roots) + 6
        group = '14' if len(studies) == 14 else '17' if run >= '53243042643' else 'pilot'
        study, share = (max(js, key=lambda j: j.work) for js in (studies, roots))
        finish = {j.name: j.end - j.origin for j in jobs}
        yield group, peers, run, study, share, (
            study.work, share.work, max(j.wait for j in ours), sum(j.wait for j in ours),
            sum(j.work for j in ours) / 60, finish['agda-verdict'], max(j.end-j.origin for j in ours),
            finish['all green'])


def checked_measures(runs):
    rows = list(measures(runs))
    # A verdict may start after all competing jobs have finished.
    # Still compare earlier Agda jobs with every peer.
    reordered = {r: sorted(js, key=lambda j: j.name != 'agda-verdict')
                 for r, js in runs.items()}
    assert [(r, peers) for _, peers, r, *_ in measures(reordered)] == [
        (r, peers) for _, peers, r, *_ in rows]
    return rows


def summary(rows):
    print('group peers run study share study_s share_s max_wait sum_wait machine_min roots_done agda_done green')
    for group, peers, run, s, r, values in rows:
        print(group, peers, run, s.name.split('studies')[1][:-1], r.name[-2], *[round(x, 1) for x in values])
    for group in ('14', 'pilot', '17'):
        selected = [r for r in rows if r[0] == group]
        for peer in ['all'] + sorted({r[1] for r in selected}):
            data = [r[-1] for r in selected if peer in ('all', r[1])]
            print(group, peer, len(data), *(f'{median(xs):g}[{min(xs):g},{max(xs):g}]' for xs in zip(*data)))


def progress(runs):
    wanted = {(run, j.id, j.name[6:-1]) for run, jobs in runs.items() if run >= '53243042643'
              for j in jobs if j.name in ('agda (routes)', 'agda (clients)', 'agda (generator)')}
    gaps = []
    for line in (HERE / 'progress.tsv').read_text().splitlines():
        run, job, part, records = line.split('\t')
        wanted.remove((run, job, part))
        t = n = 0
        for record in records.split(','):
            elapsed, count, delta = map(int, record.split('/'))
            assert count - n == delta and elapsed > t
            gaps.append(elapsed - t)
            t, n = elapsed, count
    assert not wanted
    print(len(gaps), 'progress lines, seconds from start or previous:', min(gaps), max(gaps))


if __name__ == '__main__':
    sample = read()
    summary(checked_measures(sample))
    progress(sample)
