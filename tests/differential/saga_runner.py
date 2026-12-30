"""Runs a saga scenario against the generated layers that drive a saga
(ADR-0067 stage 3b): the Python twin of saga_runner.mjs (same scenario, same
output).

usage: saga_runner.py <parent dir of the package> <package name> <scenario.json>
"""
import importlib
import json
import sys


def main() -> int:
    parent, package, scenario_path = sys.argv[1], sys.argv[2], sys.argv[3]
    sys.path.insert(0, parent)
    app = importlib.import_module(package + ".main")
    plain = importlib.import_module(package + ".adapters.plain_json")
    schema = importlib.import_module(package + ".adapters.schema")

    class Participants:
        def __init__(self):
            self.recorded = {}
            self.queue = []
            self.crash = False
            self.sends = []

        def send(self, saga_id, command, command_id):
            self.sends.append({"commandId": command_id, "command": plain.to_plain(schema.COMMAND, command)})
            outcome = self.recorded.get(command_id)
            if outcome is None:
                outcome = self.queue.pop(0) if self.queue else "retry"
                if outcome != "retry":
                    self.recorded[command_id] = outcome
            if self.crash:
                self.crash = False
                raise RuntimeError("crashed after the participant recorded the command")
            return outcome

    participants = Participants()
    runner = app.create_saga_runner(participants)
    with open(scenario_path, encoding="utf-8") as f:
        scenario = json.load(f)
    for step in scenario:
        participants.sends = []
        participants.queue = list(step.get("outcomes", []))
        participants.crash = step.get("crash") is True
        if step["op"] == "record":
            try:
                value = plain.from_plain(schema.INPUT, step["input"])
            except plain.PlainJsonError:
                out = {"error": "invalid input"}
            else:
                try:
                    out = {"result": runner.record_fact(step["saga"], step["id"], value)}
                except ValueError as e:
                    out = {"error": str(e)}
        else:
            try:
                r = runner.run_once(step["saga"])
                out = {"sent": r.sent, "recorded": r.recorded, "retry": r.retry}
            except RuntimeError as e:
                out = {"error": str(e)}
        v = runner.view(step["saga"])
        out["sends"] = participants.sends
        out["view"] = {
            "state": plain.to_plain(schema.STATE, v.state),
            "terminal": v.terminal,
            "completed": v.completed,
            "version": v.version,
            "issued": [{"at": "%d/%d" % (c.input, c.index), "command": plain.to_plain(schema.COMMAND, c.command)} for c in v.issued],
            "pending": ["%d/%d" % (c.input, c.index) for c in v.pending],
        }
        out["step"] = step["op"]
        out["saga"] = step["saga"]
        print(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
